#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;
using Count = std::uint64_t;
struct Result { int length; Count count; int next; Count ordered; };
std::vector<int> sites;
std::array<Mask, 64> neighbours{};
std::array<std::unordered_map<Mask, Result>, 64> memo;
Count calls = 0, entries = 0, peak = 0;
int first(Mask a) { return std::countr_zero(a); }
Mask bit(int i) { return Mask{1} << i; }

Mask reachable(int tip, Mask eligible) {
    Mask pending = neighbours[tip] & eligible, found = pending;
    while (pending) {
        int v = first(pending);
        pending &= pending - 1;
        Mask extra = neighbours[v] & eligible & ~found;
        pending |= extra;
        found |= extra;
    }
    return found;
}

Result longest(int tip, Mask available) {
    ++calls;
    available = reachable(tip, available);
    auto &table = memo[tip];
    auto found = table.find(available);
    if (found != table.end()) return found->second;
    Result best{0,1,-1,1};
    Mask choices = neighbours[tip] & available;
    Mask rest = available & ~choices;
    while (choices) {
        int u = first(choices);
        choices &= choices - 1;
        Result r = longest(u,rest);
        best.ordered+=r.ordered;
        if (r.length+1 == best.length) best.count += r.count;
        if (r.length+1 > best.length) {
            best.length=r.length+1;
            best.count=r.count;
            best.next=u;
        }
    }
    // Removing remembered answers only repeats work. Bound the table even
    // for inputs having many different reachable sets at one site.
    if (table.size() >= 8192) {
        entries -= table.size();
        table.clear();
    }
    table.emplace(available,best);
    ++entries;
    peak = std::max(peak,entries);
    return best;
}

int main() {
    int a;
    while (std::cin >> a) sites.push_back(a);
    int n = sites.size();
    if (!n || n >= 64) return 1;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if (std::popcount(static_cast<unsigned>(sites[i]^sites[j])) == 1) neighbours[i] |= bit(j);
    const Mask all = bit(n)-1;
    for (int start=0; start<n; ++start) {
        Mask available = all ^ bit(start);
        int v = start;
        Result r = longest(v,available);
        std::cout << sites[v] << ' ' << r.length << ' ' << r.count << ' ' << r.ordered << ' ' << sites[v];
        while (r.next != -1) {
            available &= ~neighbours[v];
            v=r.next;
            std::cout << ' ' << sites[v];
            r=longest(v,available);
        }
        std::cout << '\n';
    }
    std::cerr << calls << " recurrence visits, " << peak << " peak cached states\n";
}
