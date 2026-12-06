#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string_view>

// Keep the canonical writer's non-expression records. Validate its expression
// numbering without retaining the billion-node expression table.
int main() {
    char* raw = nullptr;
    size_t cap = 0;
    ssize_t length;
    uint64_t expressions = 0;
    uint64_t bytes = 0;
    while ((length = getline(&raw, &cap, stdin)) >= 0) {
        std::string_view line(raw, length);
        bytes += length;
        if (line.back() != '\n') throw std::runtime_error("Incomplete record");
        if (line.starts_with("{\"ie\":") || line.starts_with("{\"app\":") ||
            line.starts_with("{\"const\":") || line.starts_with("{\"forallE\":") ||
            line.starts_with("{\"bvar\":")) {
            auto pos = line.rfind("\"ie\":");
            uint64_t id = 0;
            if (pos == line.npos) throw std::runtime_error("Missing expression ID");
            auto parsed = std::from_chars(raw + pos + 5, raw + length, id);
            if (parsed.ec != std::errc{} || id != expressions++)
                throw std::runtime_error("Non-sequential expression IDs");
        } else {
            if (fwrite(raw, 1, length, stdout) != static_cast<size_t>(length))
                throw std::runtime_error("Index write failure");
        }
    }
    if (ferror(stdin) || fflush(stdout)) throw std::runtime_error("Incomplete I/O");
    free(raw);
    fprintf(stderr,"{\"expressions\":%llu,\"bytes\":%llu}\n",
            (unsigned long long)expressions,(unsigned long long)bytes);
}
