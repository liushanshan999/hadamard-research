// Enumerate the two eight-point parities c and c+g over F_2^27.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#ifdef _MSC_VER
#include <intrin.h>
unsigned first(uint32_t x) { unsigned long i; _BitScanForward(&i,x); return i; }
unsigned weight(uint32_t x) { return __popcnt(x); }
#else
unsigned first(uint32_t x) { return __builtin_ctz(x); }
unsigned weight(uint32_t x) { return __builtin_popcount(x); }
#endif

using Word = uint32_t;
constexpr unsigned n = 27, limit = 1u << n;
using Cols = std::array<Word,n>;
struct Map {
    Cols col;
    Word tab[3][512]{};
    void read() {
        for (auto &v : col) {
            std::cin >> v;
            assert(std::cin && v < limit);
        }
        for (unsigned j = 0; j < 3; ++j)
            for (Word x = 1; x < 512; ++x)
                tab[j][x] = tab[j][x & (x-1)] ^ col[9*j+first(x)];
    }
    Word operator()(Word x) const {
        return tab[0][x&511] ^ tab[1][(x>>9)&511] ^ tab[2][x>>18];
    }
};

struct System {
    Cols pivot{}, source, kernel;
    unsigned dim = 0;
    void add(Word v, Word s) {
        while (v) {
            unsigned i = first(v);
            if (!pivot[i]) {
                pivot[i] = v;
                source[i] = s;
                return;
            }
            v ^= pivot[i];
            s ^= source[i];
        }
        kernel[dim++] = s;
    }
    bool solve(Word v, Word &s) const {
        s = 0;
        while (v) {
            unsigned i = first(v);
            if (!pivot[i]) return false;
            v ^= pivot[i];
            s ^= source[i];
        }
        return true;
    }
};

int main() {
    Map j,k,l,r,a,b,h,d;
    for (Map *map : {&j,&k,&l,&r,&a,&b,&h,&d}) map->read();
    Cols orbits{};
    unsigned count = 0;
    for (unsigned i = 0; i < n; ++i) {
        Word x = 1u << i;
        assert(weight(j(x)) == 1 && j(j(x)) == x);
        if (x <= j(x)) orbits[count++] = x | j(x);
    }
    assert(count == 14);
    uint64_t tested = 0, feasible = 0, visited = 0, accepted = 0;
    for (Word g = 0; g < limit; ++g) {
        if (weight(g)%2) continue;
        ++tested;
        Word jg = j(g), kg = k(g), lg = l(g), dg = d(g), bg = b(g), hg = h(g);
        Word target = g ^ (kg & dg) ^ (jg & (hg ^ lg)) ^ (bg & lg);
        if (target & ~(jg | lg)) continue;
        System system;
        for (unsigned i = 0; i < n; ++i)
            system.add((jg & l.col[i]) ^ (lg & j.col[i]), 1u << i);
        Word c;
        if (!system.solve(target,c)) continue;
        ++feasible;
        // g=0 implies c=(Jc)(Lc), hence c is constant on J-orbits.
        const auto &kernel = g ? system.kernel : orbits;
        unsigned dim = g ? system.dim : count;
        Word p = k(c) ^ a(g), q = j(c) ^ bg, u = l(c) ^ hg, rg = r(g);
        std::array<std::array<Word,4>,n> steps;
        for (unsigned i = 0; i < dim; ++i) {
            Word x = kernel[i];
            steps[i] = {x,k(x),j(x),l(x)};
        }
        visited += 1u << dim;
        for (Word z = 0; z < (1u << dim); ++z) {
            if (z) {
                const auto &s = steps[first(z)];
                c ^= s[0]; p ^= s[1]; q ^= s[2]; u ^= s[3];
            }
            if (c ^ rg ^ (p & dg) ^ (q & u)) continue;
            ++accepted;
            std::cout << c << ' ' << g << '\n';
        }
    }
    std::cerr << tested << ' ' << feasible << ' ' << visited << ' ' << accepted << '\n';
}
