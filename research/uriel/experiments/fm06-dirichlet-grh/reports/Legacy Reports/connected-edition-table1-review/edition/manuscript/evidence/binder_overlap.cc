// Match kernel records by their full structure across two differently numbered exports.
// The hash maps use exact string equality. Unmatched base expressions occupy one bit each.
#include <simdjson.h>
#include <bit>
#include <charconv>
#include <cstdio>
#include <fstream>
#include <string>
#include <unordered_map>
#include <vector>
#include <stdexcept>
using Id = uint32_t;
using Elem = simdjson::dom::element;
constexpr Id miss = UINT32_MAX;
bool erase_binder_names = false;
bool headers_only = false;

struct SparseMap {
    std::vector<uint64_t> bits;
    std::vector<Id> rank, values;
    uint64_t count = 0;
    void put(uint64_t idx, Id v) {
        if (idx != count++) throw std::runtime_error("nonsequential ID");
        unsigned b = idx % 64;
        if (!b) { bits.push_back(0); rank.push_back(values.size()); }
        if (v != miss) { bits.back() |= uint64_t(1)<<b; values.push_back(v); }
    }
    Id get(uint64_t i) const {
        if (i>=count) throw std::runtime_error("uninitialized ID");
        auto word=bits[i/64], bit=uint64_t(1)<<(i%64);
        if (!(word&bit)) return miss;
        return values[rank[i/64]+std::popcount(word&(bit-1))];
    }
};
struct Tables {
    SparseMap name, level, expr;
    Tables(){ name.put(0,0);level.put(0,0); }
};
using Dict=std::unordered_map<std::string,Id>;
struct Decl {std::string tag, record;Id type=miss,value=miss;unsigned size=1;};
struct Ref {
    Dict names, levels, exprs;
    std::unordered_map<Id,Decl> decls;
    std::unordered_map<Id,Id> groupFor;
};
struct Stats {
    uint64_t bytes=0, common=0, exact=0, groups=0, typeDiff=0, valueDiff=0, declDiff=0;
    std::vector<Id> mismatches;
};
void number(std::string &s,uint64_t n){
    while(n>=128){s.push_back(char((n&127)|128));n>>=7;}
    s.push_back(char(n));
}
void stringval(std::string &s,std::string_view v){number(s,v.size());s.append(v);}
Id translate(Tables const &t, uint64_t x, std::string_view k) {
    if(k=="pre"||k=="param"||k=="name"||k=="typeName"||k=="induct"||k=="ctor"||k=="levelParams"||k=="all"||k=="ctors")
        return t.name.get(x);
    if(k=="arg"||k=="fn"||k=="body"||k=="type"||k=="value"||k=="struct"||k=="rhs") return headers_only ? 0 : t.expr.get(x);
    if(k=="sort"||k=="succ"||k=="max"||k=="imax"||k=="us")return t.level.get(x);
    if(x>=miss)throw std::runtime_error("out-of-range non-reference integer");
    return static_cast<Id>(x);
}
bool encode(Elem e,std::string &out,Tables const &t,std::string_view key="",bool root=false){
    using T=simdjson::dom::element_type;
    switch(e.type()){
    case T::OBJECT:
        out.push_back('{');
        for(auto [k,v]:e.get_object().value()){
            // Bound occurrences have de Bruijn indices. Keep constant names, projections,
            // binder kinds, universe parameters, and all declaration metadata unchanged.
            if(erase_binder_names && k=="name" && (key=="lam" || key=="forallE" || key=="letE"))continue;
            if(erase_binder_names && k=="binderInfo" && (key=="lam" || key=="forallE"))continue;
            if(root&&(k=="ie"||k=="il"||k=="in"))continue;
            out.push_back('k');stringval(out,k);
            if(!encode(v,out,t,k))return false;
        }
        out.push_back('}');break;
    case T::ARRAY:
        out.push_back('[');
        for(auto v:e.get_array().value())if(!encode(v,out,t,key))return false;
        out.push_back(']');break;
    case T::STRING:out.push_back('s');stringval(out,e.get_string().value());break;
    case T::INT64:case T::UINT64:{
        auto v=translate(t,e.get_uint64().value(),key);
        if(v==miss)return false;
        out.push_back('i');number(out,v);break;}
    case T::BOOL:out.push_back(e.get_bool().value()?'T':'F');break;
    default:throw std::runtime_error("unsupported record field");
    }
    return true;
}
Id mapkey(bool reference,Dict &dict,Id idx,std::string const &key){
    if(reference)return dict.try_emplace(key,idx).first->second;
    auto it=dict.find(key);return it==dict.end()?miss:it->second;
}
uint64_t get(Elem r,const char *k){return r[k].get_uint64().value();}
std::vector<Id> declnames(Elem v,std::string_view kind,Tables const &t){
    if(kind!="inductive")return {t.name.get(get(v,"name"))};
    std::vector<Id> ids;
    for(auto k:{"types","ctors","recs"})
        for(auto d:v[k].get_array().value())ids.push_back(t.name.get(get(d,"name")));
    return ids;
}
uint64_t integer(char const *&p,char const *end){
    uint64_t v;auto result=std::from_chars(p,end,v);
    if(result.ec!=std::errc{})throw std::runtime_error("malformed application index");
    p=result.ptr;return v;
}
Stats scan(FILE *f,Ref &ref,bool reference){
    Tables t; Stats st;simdjson::dom::parser parser;
    char *raw=nullptr;size_t capacity=0;ssize_t len;
    std::string key;key.reserve(1024);
    while((len=getline(&raw,&capacity,f))>=0){
        st.bytes+=len;
        std::string_view line(raw,len);
        key.clear();
        if(line.starts_with("{\"app\":{\"arg\":")){
            if(headers_only)continue;
            const char *p=raw+14,*end=raw+len;
            auto arg=t.expr.get(integer(p,end));p+=6;
            auto fn=t.expr.get(integer(p,end));p+=7;
            auto idx=integer(p,end);
            Id mapped=miss;
            if(arg!=miss&&fn!=miss){key.push_back('A');number(key,arg);number(key,fn);mapped=mapkey(reference,ref.exprs,idx,key);}
            t.expr.put(idx,mapped);continue;
        }
        auto obj=parser.parse(raw,len).value();
        uint64_t idx;
        SparseMap *table=nullptr;Dict *dict=nullptr;
        if(!obj["ie"].get(idx)){if(headers_only)continue;table=&t.expr;dict=&ref.exprs;}
        else if(!obj["in"].get(idx)){table=&t.name;dict=&ref.names;}
        else if(!obj["il"].get(idx)){table=&t.level;dict=&ref.levels;}
        if(table){auto valid=encode(obj,key,t,"",true);table->put(idx,valid?mapkey(reference,*dict,idx,key):miss);continue;}
        for(auto [k,v]:obj.get_object().value()){
            if(k=="meta")continue;
            if(k!="inductive"&&k!="thm"&&k!="axiom"&&k!="def"&&k!="opaque"&&k!="quot")throw std::runtime_error("unknown declaration");
            auto ids=declnames(v,k,t);
            if(!reference){
                bool relevant=false;
                for(auto id:ids)if(ref.groupFor.contains(id))relevant=true;
                if(!relevant)continue;
                if(ids.front()==miss||!ref.decls.contains(ids.front()))throw std::runtime_error("partly overlapping group");
                for(auto id:ids)if(!ref.groupFor.contains(id)||ref.groupFor.at(id)!=ids.front())throw std::runtime_error("inconsistent group membership");
            }
            bool valid=encode(obj,key,t);
            Decl d;d.tag=k;d.size=ids.size();d.record=valid?key:"";
            if(!headers_only && !v["type"].get(idx))d.type=t.expr.get(idx);
            if(!headers_only && !v["value"].get(idx))d.value=t.expr.get(idx);
            if(reference){
                if(!valid)throw std::runtime_error("unmatched reference in reference stream");
                if(!ref.decls.emplace(ids.front(),std::move(d)).second)throw std::runtime_error("duplicate reference declaration");
                for(auto id:ids)ref.groupFor.emplace(id,ids.front());
            }else{
                auto &prev=ref.decls.at(ids.front());
                st.common+=ids.size();st.groups++;
                if(valid&&prev.record==d.record)st.exact+=ids.size();
                else{
                    st.declDiff++;if(st.mismatches.size()<200)st.mismatches.push_back(ids.front());
                    if(d.type!=prev.type)st.typeDiff++;
                    if(d.value!=prev.value)st.valueDiff++;
                }
            }
        }
    }
    if(ferror(f))throw std::runtime_error("input read failure");
    free(raw);return st;
}
int main(int argc,char **argv){
    if(argc==3 && std::string_view(argv[2])=="--erase-binder-annotations")erase_binder_names=true;
    else if(argc==3 && std::string_view(argv[2])=="--headers-only")headers_only=true;
    else if(argc!=2)return 2;
    Ref ref;FILE *s=fopen(argv[1],"rb");if(!s)return 2;
    auto init=scan(s,ref,true);fclose(s);auto out=scan(stdin,ref,false);
    std::cout<<"{\"reference_bytes\":"<<init.bytes<<",\"input_bytes\":"<<out.bytes<<",\"reference_declarations\":"<<ref.groupFor.size()
        <<",\"common_declarations\":"<<out.common<<",\"identical_declarations\":"<<out.exact<<",\"common_groups\":"<<out.groups
        <<",\"different_groups\":"<<out.declDiff<<",\"simple_type_differences\":"<<out.typeDiff<<",\"simple_body_differences\":"<<out.valueDiff
        <<",\"first_mismatching_reference_name_ids\":[";
    for(size_t i=0;i<out.mismatches.size();i++)std::cout<<(i?",":"")<<out.mismatches[i];
    std::cout<<"]}\n";
}
