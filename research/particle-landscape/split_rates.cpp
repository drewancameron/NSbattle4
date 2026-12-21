// Paired terminal levels on one path. See rates-and-diagnostics.md for analysis.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <queue>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Counts = std::array<long long,4>;

void sample(int n, bool mirror, int reps, bool window) {
    const int seed = (window ? 1361000 : mirror ? 912000 : 871000) + n;
    std::mt19937_64 rng(seed);
    auto pick = [&](int size) { return std::uniform_int_distribution<int>(0, size-1)(rng); };
    std::vector<double> levels;
    if (window) {
        for (double x : {4., 3., 2., 1.5, 1., .75, .5, .25, 0.})
            levels.push_back(std::log(2.) - x/std::sqrt(n));
    } else levels = {.4, .625, std::log(2.)};
    int k = int(n * levels.back());
    std::vector<double> rank(n);
    std::vector<int> victim(k), parent(k), ties, descendants(n), families(n), forward(n);
    using Entry = std::pair<double, int>;
    std::vector<Entry> initial(n);
    for (int rep=0; rep<reps; ++rep) {
        for (int i=0; i<n; ++i) {
            // Uniform dyadic midpoints make reflection an exact involution.
            rank[i] = std::ldexp(double(rng() >> 12) + .5, -52);
            initial[i] = {rank[i], i};
        }
        std::priority_queue<Entry> heap(initial.begin(), initial.end());
        ties.clear();
        double worst = 0;
        int j = 0, post = 0;
        for (size_t level=0; level<levels.size(); ++level) {
            std::array<int,5> grid;
            for (int b=0; b<=4; ++b) grid[b] = int(n*levels[level]*b/4);
            for (; j<grid[4]; ++j) {
                // Keep all ties outside the heap until this maximum has cleared.
                if (ties.empty()) {
                    worst = heap.top().first;
                    while (!heap.empty() && heap.top().first==worst) {
                        ties.push_back(heap.top().second);
                        heap.pop();
                    }
                }
                // Count transitions whose PRE-event maximum is strictly below 1/2.
                // At completed index k this counts (k - first clearance)_+.
                if (worst < .5) ++post;
                else if (post) throw std::logic_error("maximum increased after clearance");
                int i = pick(int(ties.size()));
                int v = victim[j] = ties[i];
                ties[i] = ties.back();
                ties.pop_back();
                int p = pick(n-1);
                p += p>=v;
                parent[j] = p;
                double z = rank[p];
                if (mirror && 1-z<worst) z=1-z;
                rank[v] = z;
                if (z==worst) ties.push_back(v);
                else heap.emplace(z, v);
            }
            Counts bins{};
            std::fill(descendants.begin(), descendants.end(), 1);
            // Compare reverse merges with a separate forward reset at EVERY edge.
            long long total = 0;
            for (int b=3; b>=0; --b) {
                for (int i=grid[b+1]-1; i>=grid[b]; --i) {
                    int p=parent[i], v=victim[i];
                    bins[b] += 2LL*descendants[p]*descendants[v];
                    descendants[p] += descendants[v];
                    descendants[v] = 0;
                }
                total += bins[b];
                std::iota(families.begin(), families.end(), 0);
                for (int i=grid[b]; i<j; ++i) families[victim[i]]=families[parent[i]];
                std::fill(forward.begin(), forward.end(), 0);
                for (int a:families) ++forward[a];
                long long check=0;
                for (int c:forward) check += 1LL*c*(c-1);
                if (forward!=descendants || total!=check) throw std::logic_error("split mismatch");
            }
            std::cout << (mirror ? "mirror" : "copy") << ',' << n << ',' << seed << ','
                      << rep << ',' << level;
            for (auto c:bins) std::cout << ',' << c;
            std::cout << ',' << total;
            if (window) std::cout << ',' << grid[4] << ',' << post;
            std::cout << '\n';
        }
    }
}
int main(int argc, char** argv) {
    const bool holdout = argc>=2 && std::string(argv[1])=="--holdout";
    const bool window = holdout || (argc>=2 && std::string(argv[1])=="--window");
    if (argc>2+window) throw std::invalid_argument("usage: [--window|--holdout] [replicates]");
    int reps = argc==2+window ? std::stoi(argv[1+window]) : (window && !holdout ? 20000 : 10000);
    if (reps<2) throw std::invalid_argument("expected replicate count >= 2");
    std::cout << "model,N,seed,rep,level,q1,q2,q3,q4,total" << (window ? ",k,post\n" : "\n");
    if (holdout) {
        sample(65536,true,reps,true);
        return 0;
    }
    for (int n:{64,256,1024,4096,16384}) for (bool mirror:{false,true}) {
        if (window && (!mirror || n==64)) continue;
        sample(n,mirror,reps,window);
        std::cerr << n << (mirror ? " mirror" : " copy") << " done\n";
    }
}
