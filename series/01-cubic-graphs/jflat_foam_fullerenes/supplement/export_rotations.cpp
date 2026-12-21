// Export rotations only, before sorting by Tait count, including ties.
// Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
#define main submitted_driver
#include "jflat_foam_engine.cpp"
#undef main

int main() {
    for (int n=20; n<=40; n+=2) {
        vector<uint8_t> word(n/2+2,1);
        fill_n(word.begin(),12,0);
        set<vector<int>> seen;
        do {
            AdjCCW g;
            if (!fast_spiral_fullerene(n,word,g)) continue;
            if (!seen.insert(canonical_sig(g)).second) continue;
            cout << n;
            for (auto row:g) for (int v:row) cout << " " << v;
            cout << "\n";
        } while (next_permutation(word.begin(),word.end()));
    }
}
