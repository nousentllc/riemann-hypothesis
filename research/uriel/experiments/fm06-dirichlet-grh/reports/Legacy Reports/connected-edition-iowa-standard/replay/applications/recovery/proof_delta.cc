// Losslessly encode a target proof against a regular-file base. Integrity is checked separately by SHA-256.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

using U = uint64_t;
using S = int64_t;
using View = std::string_view;
void require(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }

void bytes(FILE* f, const void* p, size_t n) { require(fwrite(p,1,n,f)==n, "write"); }
void put(U x) {
    do { unsigned v=x&127; x>>=7; putchar_unlocked(v|(x?128:0)); } while(x);
}
U get() {
    U v=0;
    for (int k=0;k<=63;k+=7) {
        int c=getchar_unlocked();
        require(c>=0 && (k<63 || c<=1),"invalid integer");
        v |= U(c&127)<<k;
        if(c<128) return v;
    }
    throw std::runtime_error("truncated integer");
}
void transfer(FILE* from, FILE* to, U n) {
    static std::array<char,65536> buf;
    while(n) {
        size_t len=std::min<U>(n,buf.size());
        require(fread(buf.data(),1,len,from)==len,"truncated literal");
        bytes(to,buf.data(),len); n-=len;
    }
}
struct Reader {
    FILE* f; char* data=nullptr; size_t capacity=0;
    explicit Reader(FILE* file):f(file) {}
    ~Reader(){free(data);}
    View next() {
        auto n=getline(&data,&capacity,f);
        require(n>0,"missing proof row");
        return View(data,n);
    }
};
struct Token { size_t start,end; U value; };
struct Tokens {
    std::array<Token,48> parts;
    int count=0;
    bool scan(View v) {
        count=0;
        for(size_t i=0;i<v.size();) {
            unsigned d=unsigned(v[i]-'0');
            if(d>9) { ++i; continue; }
            size_t start=i;
            U value=0;
            while(i<v.size() && (d=unsigned(v[i]-'0'))<10) {
                if(i-start>=15) return false;
                value=value*10+d; ++i;
            }
            if((i-start>1 && v[start]=='0') || count==int(parts.size())) return false;
            parts[count++]={start,i,value};
        }
        return true;
    }
};
bool same_layout(View a,const Tokens& x,View b,const Tokens& y) {
    if(x.count!=y.count) return false;
    size_t pos=0,other=0;
    for(int i=0;i<x.count;i++) {
        if(a.substr(pos,x.parts[i].start-pos)!=b.substr(other,y.parts[i].start-other)) return false;
        pos=x.parts[i].end; other=y.parts[i].end;
    }
    return a.substr(pos)==b.substr(other);
}
struct Predictor {
    struct Slot { U key=0; S diff=0; };
    static constexpr U N=1<<19;
    std::vector<Slot> exact=std::vector<Slot>(N);
    std::vector<S> nearby=std::vector<S>(1<<20);
    unsigned group(View line, const Token& token) const {
        // Separate name and expression IDs where their number ranges overlap.
        auto before=line.substr(0,token.start);
        auto suffix=[&](View s){return before.size()>=s.size() && before.substr(before.size()-s.size())==s;};
        if(suffix("\"in\":")||suffix("\"name\":")||suffix("\"pre\":")||suffix("\"typeName\":")) return 1;
        if(suffix("\"il\":")||suffix("\"sort\":")||suffix("\"succ\":")) return 2;
        if(suffix("\"ie\":")||suffix("\"fn\":")||suffix("\"arg\":")||suffix("\"type\":")||
           suffix("\"body\":")||suffix("\"value\":")||suffix("\"struct\":")) return 0;
        return 3;
    }
    U key(U value,unsigned group) const { return (value<<2)+group+1; }
    size_t slot(U key) const {return (key*11400714819323198485ull)>>(64-19);}
    size_t page(U value,unsigned group) const {return (((value>>10)*7+group*9973)&(nearby.size()-1));}
    S guess(U value,unsigned group) const {
        const U id=key(value,group);
        const auto& e=exact[slot(id)];
        return e.key==id ? e.diff : (value<1024?0:nearby[page(value,group)]);
    }
    void observe(U value,unsigned group,S diff) {
        exact[slot(key(value,group))]={key(value,group),diff};
        if(value>=1024) nearby[page(value,group)]=diff;
    }
};
U zig(S x){return x<0?U(-(x+1))*2+1:U(x)*2;}
S unzig(U x){return x%2?-S(x/2)-1:S(x/2);}
void encode_row(View a, View b, Predictor& model) {
    if(a==b){putchar_unlocked('E');return;}
    Tokens x,y;
    if(!x.scan(a)||!y.scan(b)||!same_layout(a,x,b,y)){
        putchar_unlocked('R');put(b.size());bytes(stdout,b.data(),b.size());return;
    }
    U mask=0;
    std::array<U,48> corrections{};
    for(int i=0;i<x.count;i++) {
        const auto& t=x.parts[i]; unsigned group=model.group(a,t);
        S diff=S(y.parts[i].value)-S(t.value);
        S correction=diff-model.guess(t.value,group);
        if(correction) {mask|=1ull<<i;corrections[i]=zig(correction);}
        model.observe(t.value,group,diff);
    }
    putchar_unlocked(mask?'C':'A');
    if(mask){put(mask);for(int i=0;i<x.count;i++) if(mask&(1ull<<i)) put(corrections[i]);}
}
void decode_row(View a, Predictor& model) {
    int flag=getchar_unlocked();
    if(flag=='E'){bytes(stdout,a.data(),a.size());return;}
    if(flag=='R'){transfer(stdin,stdout,get());return;}
    require(flag=='C'||flag=='A',"row opcode");
    Tokens x;
    require(x.scan(a),"base tokenization");
    U mask=flag=='C'?get():0;
    require((mask>>x.count)==0,"invalid correction mask");
    size_t pos=0;
    std::string line;
    line.reserve(a.size()+16);
    for(int i=0;i<x.count;i++){
        const auto& t=x.parts[i]; unsigned group=model.group(a,t);
        const S diff=model.guess(t.value,group)+((mask&(1ull<<i))?unzig(get()):0);
        require(S(t.value)+diff>=0,"invalid reconstruction");
        line.append(a.substr(pos,t.start-pos));
        char buffer[32];
        auto result=std::to_chars(buffer,buffer+sizeof(buffer),S(t.value)+diff);
        line.append(buffer,result.ptr-buffer);
        model.observe(t.value,group,diff);
        pos=t.end;
    }
    line.append(a.substr(pos));bytes(stdout,line.data(),line.size());
}
int main(int argc,char** argv) {
  try {
    require(argc>=3,"use encode BASE PLAN or decode BASE; target or delta on stdin");
    FILE* base=fopen(argv[2],"rb"); require(base,"missing base");
    Reader source(base),target(stdin);
    Predictor model;
    if(std::string(argv[1])=="encode" && argc==4){
        std::ifstream plan(argv[3]); require(bool(plan),"plan open");
        bytes(stdout,"FM06D1\n",7);
        char kind; U low,high,start,end,position=0;
        while(plan>>kind>>low>>high>>start>>end){
            require(high>low && low==position,"plan coverage");
            putchar_unlocked(kind);
            if(kind=='L'){put(high-low);transfer(stdin,stdout,high-low);}
            else {
                require(kind=='P' && end>start && fseeko(base,start,SEEK_SET)==0,"plan alignment");
                put(start);put(end-start);
                U i=start,j=low;
                while(i<end && j<high){View a=source.next(),b=target.next();i+=a.size();j+=b.size();encode_row(a,b,model);}
                require(i==end && j==high,"end offsets differ");
            }
            position=high;
        }
        require(plan.eof() && position>0,"incomplete plan");
        putchar_unlocked('Z');
    } else {
        bool ordered=std::string(argv[1])=="decode-ordered";
        require((std::string(argv[1])=="decode" || ordered) && argc==3,"arguments");
        char magic[7];require(fread(magic,1,7,stdin)==7 && memcmp(magic,"FM06D1\n",7)==0,"delta format");
        for(;;){
            int flag=getchar_unlocked(); if(flag=='Z')break;
            if(flag=='L'){transfer(stdin,stdout,get());continue;}
            require(flag=='P',"interval opcode");U start=get(),length=get();
            if(!ordered) require(fseeko(base,start,SEEK_SET)==0,"base seek");
            U done=0;while(done<length){auto line=source.next();done+=line.size();decode_row(line,model);}
            require(done==length,"last base row");
        }
        require(getchar_unlocked()==EOF&&!ferror(stdin),"trailing delta bytes");
    }
    require(fflush(stdout)==0 && !ferror(stdout),"final write");
    fclose(base);return 0;
  } catch(const std::exception& e){fprintf(stderr,"proof_delta: %s\n",e.what());return 1;}
}
