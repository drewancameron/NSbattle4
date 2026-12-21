// Exploratory tests of two conjectures. Build and run from the repository root.
// c++ -O3 -std=c++17 research/particle-landscape/pilot.cpp -o /tmp/ns-pilot
// /tmp/ns-pilot > /tmp/ns-pilot.csv
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

struct Observation { double value, fit, alternative; };
struct Site { double x, y, rank, likelihood; };
using Engine = std::mt19937_64;

void report(const std::string& model, int n, int seed, const std::string& field, double t,
            const std::vector<Observation>& data) {
    const double m = data.size();
    double mean = 0, fit = 0, alt = 0, neg = 0;
    for (auto p : data) {
        mean += p.value/m;
        fit += p.fit/m;
        alt += p.alternative/m;
        neg += (p.alternative < 0)/m;
    }
    double v = 0, spread = 0;
    for (auto p : data) {
        v += n*(p.value-mean)*(p.value-mean)/(m-1);
        spread += (p.fit-fit)*(p.fit-fit)/(m-1);
    }
    double se2 = 0, varse2 = 0;
    for (auto p : data) {
        const double u = n*(p.value-mean)*(p.value-mean)*m/(m-1)-v;
        se2 += std::pow(p.fit-fit-u,2)/(m*(m-1));
        varse2 += u*u/(m*(m-1));
    }
    std::cout << model << ',' << n << ',' << seed << ',' << m << ',' << field << ',' << t
              << ',' << v << ',' << std::sqrt(varse2) << ',' << fit << ',' << std::sqrt(spread)
              << ',' << fit-v << ',' << std::sqrt(se2) << ',' << alt << ',' << neg << std::endl;
}

void test(const std::string& model, int n, int seed, int repeats) {
    const bool mirror = model == "mirror", g5 = model == "G5";
    const double t = mirror ? std::log(2.) : 1.;
    const int k = static_cast<int>(n*t);
    Engine rng(seed);
    std::normal_distribution<double> normal;
    std::uniform_real_distribution<double> uniform;
    auto index = [&](int size) { return std::uniform_int_distribution<int>(0,size-1)(rng); };
    auto site = [g5](double x, double y) {
        const double u = x-1.;
        const double v = g5 ? (u*u-u*y+y*y)/3. : (x*x+y*y)/2.;
        // In G5 the ordering variable is half the potential, not a probability.
        return Site{x,y,g5 ? v : -std::expm1(-v),std::exp(-v)};
    };
    auto priorEnergy = [g5](Site s) { return .5*(s.x*s.x+s.y*s.y*(g5 ? .25 : 1.)); };
    std::vector<Observation> clock, evidence;
    std::vector<Site> live(n);
    std::vector<int> family(n), count(n), ties(n);
    std::vector<double> q(n), residual(n);
    for (int rep=0; rep<repeats; ++rep) {
        double liveSum=0, total=0;
        for (int i=0; i<n; ++i) {
            if (mirror) live[i]={0,0,uniform(rng),1};
            else {
                const double x = normal(rng), y = normal(rng)*(g5 ? 2. : 1.);
                live[i]=site(x,y);
            }
            family[i]=i;
            count[i]=1;
            q[i]=1;
            liveSum+=live[i].likelihood;
        }
        const double initialMean=liveSum/n;
        for (int i=0; i<n; ++i) residual[i]=live[i].likelihood-liveSum/n;
        for (int j=1; j<=k; ++j) {
            double worst=-1;
            int size=0;
            for (int i=0; i<n; ++i) {
                if (live[i].rank>worst) { size=0; worst=live[i].rank; }
                if (live[i].rank==worst) ties[size++]=i;
            }
            const int victim=ties[index(size)];
            int parent=index(n-1);
            parent+=(parent>=victim);
            const int d=family[victim], p=family[parent];
            Site child=live[parent];
            if (mirror) {
                if (1.-child.rank<worst) child.rank=1.-child.rank;
            } else {
                for (int attempt=0; attempt<4; ++attempt) {
                    const double x=child.x+normal(rng)/std::sqrt(8.);
                    const double y=child.y+normal(rng)/std::sqrt(8.);
                    const auto candidate=site(x,y);
                    const double u=uniform(rng);
                    if (candidate.rank<worst && std::log(u)<priorEnergy(child)-priorEnergy(candidate))
                        child=candidate;
                }
            }
            const double before=std::exp(-(j-1.)/n), after=std::exp(-double(j)/n);
            const double width=before-after, old=live[victim].likelihood;
            const double survivorMean=(liveSum-old)/(n-1);
            // For the total, subtract survivorMean times each family's change in unit mass.
            // The dense reference implementation below costs O(N) per update.
            for (int a=0; a<n; ++a) {
                const int survivors=count[a]-(a==d);
                const double eta=(a==p)-double(survivors)/(n-1);
                q[a]+=eta;
                const double unitChange=(n*width-before)*(a==d)+after*(a==p)-width*survivors;
                residual[a]-=survivorMean*unitChange;
            }
            // Change of the uncentred total of each family (multiplied by N).
            residual[d]+=n*width*old-before*old;
            residual[p]+=after*child.likelihood;
            for (int i=0; i<n; ++i) if (i!=victim) residual[family[i]]-=width*live[i].likelihood;
            total+=width*old;
            liveSum+=child.likelihood-old;
            --count[d]; ++count[p];
            family[victim]=p;
            live[victim]=child;
        }
        total+=std::exp(-double(k)/n)*liveSum/n;
        double worst=0, c=0, s=0, e=0, checkTotal=0, checkClock=0;
        for (int a=0; a<n; ++a) {
            worst=std::max(worst,live[a].rank);
            c+=std::pow(count[a]-q[a],2)/n;
            s+=double(count[a])*count[a]/n;
            e+=residual[a]*residual[a]/n;
            checkTotal+=residual[a];
            checkClock+=count[a]-q[a];
        }
        if (std::abs(checkTotal/n-total+initialMean)>1e-9)
            throw std::logic_error("unbalanced total");
        if (std::abs(checkClock)>1e-7) throw std::logic_error("unbalanced clock");
        if (!g5) clock.push_back({-std::log(worst),c,s-1.-double(k)/n});
        if (!mirror) evidence.push_back({total,e,0});
    }
    if (!g5) report(model,n,seed,"clock",t,clock);
    if (!mirror) report(model,n,seed,"evidence",t,evidence);
}

int main() {
    std::cout << std::setprecision(9)
              << "model,N,seed,runs,field,H,N_variance,mcse,mean_gram,sd_gram,paired_difference,paired_mcse,clock_subtraction,clock_negative_fraction\n";
    for (const int n : {64,256,1024}) {
        test("G0",n,84000+n,5000);
        test("G5",n,85000+n,5000);
        test("mirror",n,86000+n,10000);
    }
}
