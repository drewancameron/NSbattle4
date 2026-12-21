// Exploratory check of the split-time and different-family predictions.
// c++ -O3 -std=c++17 pairs.cpp -o /tmp/ns-pairs && /tmp/ns-pairs > /tmp/ns-pairs.csv
#include <algorithm>
#include <array>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>

struct Mean {
    double avg=0, ss=0;
    int reps=0;
    void add(double v) {
        const double delta=v-avg;
        avg+=delta/++reps;
        ss+=delta*(v-avg);
    }
    double se() const { return std::sqrt(ss/(reps*(reps-1.))); }
};
double pairIntegral(bool reflect, double u) {
    if (!reflect) return 2*std::expm1(u);
    const double d=1.5*std::exp(u)-.4*std::exp(2*u)-.1*std::exp(-3*u)-1;
    return d+1.5*std::expm1(u)-.2*std::expm1(2*u)+std::expm1(-3*u)/30;
}

void check(bool reflect, int n, int reps) {
    const double t=std::log(2.);
    const int k=int(n*t), cap=2*n, seed=(reflect ? 77100 : 78200)+n;
    std::mt19937_64 engine(seed);
    std::uniform_real_distribution<double> uniform;
    auto index=[&](int m){ return std::uniform_int_distribution<int>(0,m-1)(engine); };
    std::vector<int> family(n), ties(n), victim(k), parent(k), descendants(n);
    std::vector<double> x(n), sums(n);
    Mean fixed, hit, sameFixed;
    std::array<Mean,4> bins;
    int failed=0;
    for (int r=0; r<reps; ++r) {
        for (int i=0; i<n; ++i) { family[i]=i; x[i]=uniform(engine); }
        auto observe=[&](Mean& different, bool grid) {
            std::fill(sums.begin(),sums.end(),0.);
            double sum=0, same=0, diag=0;
            for (int i=0; i<n; ++i) {
                double z=x[i]-.25;
                sum+=z;
                diag+=z*z;
                sums[family[i]]+=z;
            }
            for (auto v:sums) same+=v*v;
            different.add((sum*sum-same)/(n-1));
            if (grid) sameFixed.add((same-diag)/(n-1));
        };
        bool cleared=false;
        for (int j=0; j<=cap; ++j) {
            double worst=-1;
            int m=0;
            for (int i=0; i<n; ++i) {
                if (x[i]>worst) { worst=x[i]; m=0; }
                if (x[i]==worst) ties[m++]=i;
            }
            if (!cleared && (worst<.5 || j==cap)) {
                if (worst>=.5) ++failed;
                observe(hit,false);
                cleared=true;
            }
            if (j==k) {
                observe(fixed,true);
                std::fill(descendants.begin(),descendants.end(),1);
                std::array<int,4> counts{};
                for (int i=k-1; i>=0; --i) {
                    int b=0;
                    while (b<3 && i>=int(n*t*(b+1)/4)) ++b;
                    int p=parent[i], v=victim[i];
                    counts[b]+=2*descendants[p]*descendants[v];
                    descendants[p]+=descendants[v];
                    descendants[v]=0;
                }
                std::vector<int> forward(n);
                for (int a:family) ++forward[a];
                if (forward!=descendants) throw std::logic_error("ancestor mismatch");
                int pairs=0;
                for (int a:forward) pairs+=a*(a-1);
                for (int b=0; b<4; ++b) {
                    bins[b].add(counts[b]/(n-1.));
                    pairs-=counts[b];
                }
                if (pairs) throw std::logic_error("split mismatch");
            }
            if (j>=k && cleared) break;
            const int v=ties[index(m)];
            int p=index(n-1);
            p+=(p>=v);
            if (j<k) { parent[j]=p; victim[j]=v; }
            family[v]=family[p];
            double z=x[p];
            if (reflect && z>0 && 1-z<worst) z=1-z;
            x[v]=z;
        }
    }
    auto row=[&](const char* name, int b, Mean v, double target, bool known=true) {
        std::cout<<(reflect ? "mirror" : "copy")<<','<<n<<','<<seed<<','<<reps<<','<<failed
                 <<','<<name<<','<<b<<','<<v.avg<<','<<v.se()<<',';
        if (known) std::cout<<target;
        std::cout<<'\n';
    };
    for (int b=0; b<4; ++b)
        row("split",b+1,bins[b],pairIntegral(reflect,t*(4-b)/4)-pairIntegral(reflect,t*(3-b)/4));
    row("same_fixed",0,sameFixed,1./24,!reflect);
    row("different_fixed",0,fixed,(2-t)/16,!reflect);
    row("different_hit",0,hit,0);
}
int main() {
    std::cout<<std::setprecision(10)
             <<"model,N,seed,runs,misses,statistic,quarter,mean,mcse,predicted_limit\n";
    for (int n:{64,256,1024}) for (bool reflect:{false,true}) check(reflect,n,10000);
}
