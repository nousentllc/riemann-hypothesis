// Locate a conservative subset of original NDJSON records for Lake's statement comparator.
// Fingerprints select candidates only. The official parser and comparator receive raw original bytes.
// Binder labels are ignored by this filter, so it can retain extra records. No proof verdict is
// inferred from a fingerprint. Any missing reference fails during the separate validation step.
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using U=uint64_t;
using V=std::string_view;
constexpr U absent=0;
static constexpr U base=1469598103934665603ULL;
U mix(U a,U b){b^=b>>30;b*=0xbf58476d1ce4e5b9ULL;b^=b>>27;b*=0x94d049bb133111ebULL;b^=b>>31;return (a^b)*1099511628211ULL;}
U hashtext(V s){U h=base;for(unsigned char c:s)h=(h^c)*1099511628211ULL;return h;}
void require(bool ok,const char *why){if(!ok)throw std::runtime_error(why);}
size_t pos(V s,V key){size_t i=s.find(key);require(i!=V::npos,"missing field");return i+key.size();}
U parse(V s,size_t i){U n=0;auto r=std::from_chars(s.data()+i,s.data()+s.size(),n);require(r.ec==std::errc(),"expected unsigned integer");return n;}
U num(V s,V key){return parse(s,pos(s,key));}
bool has(V s,V key){return s.find(key)!=V::npos;}
V quoted(V s,V key){size_t i=pos(s,key);size_t j=i;while(j<s.size()&&s[j]!='"'){if(s[j]=='\\')++j;++j;}require(j<s.size(),"unterminated string");return s.substr(i,j-i);}
U nameString(U parent,V s){return mix(mix(13,parent),hashtext(s));}
U dotted(V s){U h=base;while(!s.empty()){auto i=s.find('.');h=nameString(h,s.substr(0,i));if(i==V::npos)break;s.remove_prefix(i+1);}return h;}
struct Filter {
    std::unordered_set<U> wantedNodes,wantedDecls;
    std::unordered_set<U> extras{dotted("LFunction_ne_zero_of_half_lt_re"),dotted("FM06.FinalFinite.bach"),dotted("FM06.FinalFinite.miller")};
    std::unordered_set<U> extraExpressions;
    std::unordered_map<uint32_t,U> expr;
    std::vector<U> names{base}, levels{base};
    bool learning=true;
    size_t seen=0, copied=0;
    U exprAt(U id)const{auto it=expr.find(id);return it==expr.end()?absent:it->second;}
    U ref(V s,V key)const{return exprAt(num(s,key));}
    void set(std::vector<U>& v,U id,U val){require(v.size()==id,"nonsequential name/level");v.push_back(val);}
    U array(V s,V key,const std::vector<U>& v,U acc){
        size_t i=pos(s,key);
        while(s.at(i)!=']'){auto j=s.find_first_of(",]",i);require(j!=V::npos,"array");acc=mix(acc,v.at(parse(s,i)));i=j;if(s[i]==',')++i;}
        return acc;
    }
    U pair(U tag,U a,U b)const{return a&&b?mix(mix(tag,a),b):absent;}
    void keep(V line){if(!learning){require(std::fwrite(line.data(),1,line.size(),stdout)==line.size(),"write");++copied;}}
    void read(V line){
        ++seen;
        if(line.starts_with("{\"meta\":")){keep(line);return;}
        if(line.starts_with("{\"in\":")){
            auto parent=names.at(num(line,"\"pre\":"));
            auto h=has(line,"\"num\":{")?mix(mix(17,parent),num(line,"\"i\":")):nameString(parent,quoted(line,"\"str\":\""));
            set(names,num(line,"\"in\":"),h);keep(line);return;
        }
        if(line.starts_with("{\"il\":")){
            U h;
            if(has(line,"\"succ\":"))h=mix(21,levels.at(num(line,"\"succ\":")));
            else if(has(line,"\"param\":"))h=mix(22,names.at(num(line,"\"param\":")));
            else if(has(line,"\"imax\":["))h=array(line,"\"imax\":[",levels,23);
            else h=array(line,"\"max\":[",levels,24);
            set(levels,num(line,"\"il\":"),h);keep(line);return;
        }
        U h=absent,id=0;
        if(line.starts_with("{\"app\":")){
            U a=exprAt(parse(line,14));
            if(!a)return;
            U f=ref(line,"\"fn\":");if(!f)return;
            h=pair(30,f,a);
            if(extraExpressions.count(f)&&extraExpressions.count(a))wantedNodes.insert(h);
            id=num(line,"\"ie\":");
        }else if(line.starts_with("{\"const\":")){
            U n=names.at(num(line,"\"name\":"));
            h=array(line,"\"us\":[",levels,mix(31,n));id=num(line,"\"ie\":");
            if(extras.count(n)){extraExpressions.insert(h);wantedNodes.insert(h);}
        }else if(line.starts_with("{\"bvar\":")){h=mix(32,num(line,"\"bvar\":"));id=num(line,"\"ie\":");}
        else if(line.starts_with("{\"forallE\":")){h=pair(33,ref(line,"\"body\":"),ref(line,"\"type\":"));id=num(line,"\"ie\":");}
        else if(line.starts_with("{\"ie\":")){
            id=parse(line,6);
            if(has(line,"\"lam\":{"))h=pair(34,ref(line,"\"body\":"),ref(line,"\"type\":"));
            else if(has(line,"\"letE\":{"))h=pair(35,ref(line,"\"value\":"),pair(36,ref(line,"\"body\":"),ref(line,"\"type\":")));
            else if(has(line,"\"sort\":"))h=mix(37,levels.at(num(line,"\"sort\":")));
            else if(has(line,"\"natVal\":\""))h=mix(38,hashtext(quoted(line,"\"natVal\":\"")));
            else if(has(line,"\"strVal\":\""))h=mix(39,hashtext(quoted(line,"\"strVal\":\"")));
            else if(has(line,"\"proj\":{"))h=pair(40,ref(line,"\"struct\":"),mix(names.at(num(line,"\"typeName\":")),num(line,"\"idx\":")));
            else throw std::runtime_error("unhandled expression kind");
        }else{
            require(line.starts_with("{\"def\":")||line.starts_with("{\"axiom\":")||line.starts_with("{\"thm\":")||line.starts_with("{\"opaque\":")||line.starts_with("{\"inductive\":")||line.starts_with("{\"quot\":"),"unhandled declaration");
            size_t i=0;bool wanted=false;
            while((i=line.find("\"name\":",i))!=V::npos){
                i+=7;U n=names.at(parse(line,i));if(learning)wantedDecls.insert(n);else if(wantedDecls.count(n))wanted=true;
            }
            if(wanted)keep(line);
            return;
        }
        if(!h)return;
        if(learning)wantedNodes.insert(h);
        if(wantedNodes.count(h)){
            require(id<=UINT32_MAX,"expression index exceeds selected format");
            expr[(uint32_t)id]=h;keep(line);
        }
    }
    void process(FILE* file){
        char *raw=nullptr;size_t capacity=0;ssize_t len;
        while((len=getline(&raw,&capacity,file))>=0)read(V(raw,len));
        free(raw);require(!ferror(file),"read failure");
    }
    void reset(){learning=false;expr.clear();names.assign(1,base);levels.assign(1,base);seen=0;}
};
int main(int argc,char** argv){
    try{
        require(argc==2,"usage: select_records challenge.ndjson < solution.ndjson");
        Filter f;
        FILE* input=fopen(argv[1],"rb");require(input,"cannot open challenge");f.process(input);fclose(input);f.reset();
        f.process(stdin);fprintf(stderr,"input_records=%zu selected_records=%zu template_node_keys=%zu selected_expression_ids=%zu\n",f.seen,f.copied,f.wantedNodes.size(),f.expr.size());
        require(fflush(stdout)==0,"flush");
    }catch(const std::exception& e){fprintf(stderr,"%s\n",e.what());return 2;}
}
