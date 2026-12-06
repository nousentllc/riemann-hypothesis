// Count bytes used by decimal numerals outside JSON strings. Read-only streaming scanner.
#include <array>
#include <cstdio>
#include <cstdint>
#include <iostream>
#include <stdexcept>

int main() {
    std::array<unsigned char,1<<16> buf;
    uint64_t total=0, digits=0, numbers=0, width=0, lines=0;
    std::array<uint64_t,22> widths{};
    bool quoted=false,escape=false;
    size_t n;
    while((n=fread(buf.data(),1,buf.size(),stdin))>0){
        total+=n;
        for(size_t i=0;i<n;++i){
            unsigned char c=buf[i];
            if(c=='\n')++lines;
            if(quoted) {
                if(escape)escape=false;
                else if(c=='\\')escape=true;
                else if(c=='"')quoted=false;
            } else if(c>='0' && c<='9'){
                ++digits; ++width;
            } else {
                if(width){++widths[width<21?width:21];++numbers;width=0;}
                if(c=='"')quoted=true;
            }
        }
    }
    if(ferror(stdin)||quoted||width){std::cerr<<"Incomplete stream\n";return 1;}
    std::cout<<"{\"bytes\":"<<total<<",\"lines\":"<<lines<<",\"unquoted_digit_bytes\":"<<digits
             <<",\"other_bytes\":"<<(total-digits)<<",\"digit_runs\":"<<numbers<<",\"widths_1_to_20_then_overflow\":[";
    for(int i=1;i<=21;i++)std::cout<<(i==1?"":",")<<widths[i];
    std::cout<<"]}\n";
}
