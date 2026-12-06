// Emit sparse name landmarks with byte and record offsets. The stream stays read-only.
#include <cstdint>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string_view>

uint64_t fingerprint(std::string_view name) {
    uint64_t h = 14695981039346656037ULL;
    for (unsigned char c : name) h = (h ^ c) * 1099511628211ULL;
    return h;
}

uint64_t app_signature(std::string_view line) {
    if (line.substr(0,7) != "{\"app\":") {
        return fingerprint(line.substr(0,7));
    }
    std::array<uint64_t,3> values{};
    int count=0;
    for(size_t i=0;i<line.size() && count<3;) {
        if(line[i]<'0'||line[i]>'9') {++i;continue;}
        uint64_t value=0;
        while(i<line.size() && line[i]>='0' && line[i]<='9') value=value*10+line[i++]-'0';
        values[count++]=value;
    }
    if(count!=3)return 17;
    auto distance=[](uint64_t x,uint64_t y){return x>=y && x-y<131072 ? x-y : 131072;};
    return (distance(values[2],values[0])<<19) ^ distance(values[2],values[1]);
}

int main(int argc,char**) {
    char* data = nullptr;
    size_t capacity = 0;
    uint64_t row = 0, offset = 0, earlier = 0;
    ssize_t got;
    uint64_t rolling=0, last=0;
    std::array<uint64_t,8> window{};
    constexpr uint64_t prime=1099511628211ULL;
    uint64_t power=1;
    for (size_t i=0;i<window.size();++i) power*=prime;
    const bool dense=argc==2;
    while ((got = getline(&data, &capacity, stdin)) >= 0) {
        std::string_view line(data, got);
        if (dense) {
            uint64_t value=app_signature(line);
            size_t index=row%window.size();
            rolling=rolling*prime + value - window[index]*power;
            window[index]=value;
            uint64_t mix=rolling;
            mix^=mix>>30;mix*=0xbf58476d1ce4e5b9ULL;
            mix^=mix>>27;mix*=0x94d049bb133111ebULL;mix^=mix>>31;
            if((mix&511)==0 && row-last>=16) {
                std::printf("x%016llx %llu %llu\n",(unsigned long long)rolling,
                            (unsigned long long)row,(unsigned long long)offset);
                last=row;
            }
        }
        if (line.substr(0,6) == "{\"in\":") {
            constexpr std::string_view tag = "\"str\":\"";
            const auto pos = line.rfind(tag);
            if (pos != line.npos) {
                auto leaf = line.substr(pos + tag.size());
                const auto h = fingerprint(leaf);
                // Combining adjacent selected names lowers ambiguity for repeated field names.
                if (leaf.size() > 10 && h % 16 == 0) {
                    if (earlier) std::printf("%016llx%016llx %llu %llu\n",
                        (unsigned long long)earlier, (unsigned long long)h,
                        (unsigned long long)row, (unsigned long long)offset);
                    earlier=h;
                }
            }
        }
        ++row;
        offset+=got;
    }
    std::free(data);
    return std::ferror(stdin) != 0;
}
