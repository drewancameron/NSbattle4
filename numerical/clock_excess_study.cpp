// Independent simulation of the two-dimensional G0 Gaussian fixture.
// Build: c++ -std=c++17 -O3 numerical/clock_excess_study.cpp -o /tmp/clock_excess
// Run:   /tmp/clock_excess 512 4 5000 815124
//        /tmp/clock_excess 512 ideal 5000 815120
// Each invocation prints a CSV header and three rows for one population and kernel.
// Standard-library random distributions can produce different streams across platforms.

#include <algorithm>
#include <array>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <exception>
#include <iomanip>
#include <iostream>
#include <iterator>
#include <limits>
#include <map>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>

namespace {

using Engine = std::mt19937_64;

struct Particle {
    double x;
    double y;
    double squared_radius;
};

template <typename Integer>
Integer parse_integer(std::string_view text, std::string_view name) {
    Integer value{};
    const auto end = text.data() + text.size();
    const auto result = std::from_chars(text.data(), end, value);
    if (result.ec != std::errc{} || result.ptr != end) {
        throw std::invalid_argument("Invalid integer for " + std::string(name));
    }
    return value;
}

int draw_index(int count, Engine& random) {
    return std::uniform_int_distribution<int>(0, count - 1)(random);
}

// z(x) = Pr(||X||² < ||x||²) for a standard bivariate Gaussian X.
double prior_mass(double squared_radius) {
    return -std::expm1(-squared_radius / 2.0);
}

class Simulator {
public:
    Simulator(int population, int attempts, std::uint64_t seed)
        : population_(population), attempts_(attempts), random_(seed) {}

    std::array<int, 3> observation_events() const {
        return {population_ / 2, population_, 2 * population_};
    }

    std::array<double, 3> run() {
        std::vector<Particle> live(population_);
        // The last entry contains every label at the worst likelihood, including copies.
        std::map<double, std::vector<int>> labels_by_radius;
        for (int label = 0; label < population_; ++label) {
            const double x = normal_(random_);
            const double y = normal_(random_);
            live[label] = {x, y, x * x + y * y};
            labels_by_radius[live[label].squared_radius].push_back(label);
        }

        const auto events = observation_events();
        std::array<double, 3> errors{};
        std::size_t observation = 0;
        for (int event = 1; event <= events.back(); ++event) {
            auto worst = std::prev(labels_by_radius.end());
            const double cutoff = worst->first;
            auto& tied = worst->second;
            const int offset = tied.size() == 1 ? 0 : draw_index(static_cast<int>(tied.size()), random_);
            const int victim = tied[offset];
            tied[offset] = tied.back();
            tied.pop_back();
            if (tied.empty()) labels_by_radius.erase(worst);

            // Both modes draw the parent label. Exact refresh uses only the cutoff.
            int parent = draw_index(population_ - 1, random_);
            if (parent >= victim) ++parent;
            Particle birth = attempts_ ? mutate(live[parent], cutoff) : refresh(cutoff);
            live[victim] = birth;
            labels_by_radius[birth.squared_radius].push_back(victim);

            if (event == events[observation]) {
                const double mass = prior_mass(labels_by_radius.rbegin()->first);
                const double time = static_cast<double>(event) / population_;
                errors[observation++] = std::sqrt(population_) * (-std::log(mass) - time);
            }
        }
        return errors;
    }

private:
    Particle refresh(double cutoff) {
        const double radius_squared = -2.0 * std::log1p(-uniform_(random_) * prior_mass(cutoff));
        const double angle = 6.2831853071795864769 * uniform_(random_);
        return {std::sqrt(radius_squared) * std::cos(angle),
                std::sqrt(radius_squared) * std::sin(angle), radius_squared};
    }

    Particle mutate(Particle state, double cutoff) {
        const double proposal_sd = 1.0 / std::sqrt(8.0);
        for (int step = 0; step < attempts_; ++step) {
            const double x = state.x + proposal_sd * normal_(random_);
            const double y = state.y + proposal_sd * normal_(random_);
            const double proposed = x * x + y * y;
            const double u = uniform_(random_);
            if (proposed < cutoff &&
                (proposed <= state.squared_radius || u < std::exp((state.squared_radius - proposed) / 2.0))) {
                state = {x, y, proposed};
            }
        }
        return state;
    }

    int population_;
    int attempts_;
    Engine random_;
    std::normal_distribution<double> normal_;
    std::uniform_real_distribution<double> uniform_;
};

struct VarianceEstimate {
    double variance;
    double mcse;
};

VarianceEstimate estimate_variance(const std::vector<double>& errors) {
    const double count = static_cast<double>(errors.size());
    const double mean = std::accumulate(errors.begin(), errors.end(), 0.0) / count;
    double sum_squares = 0;
    double sum_fourth_powers = 0;
    for (double error : errors) {
        const double square = (error - mean) * (error - mean);
        sum_squares += square;
        sum_fourth_powers += square * square;
    }
    // Independent-run Monte Carlo SE from the empirical variance of (X - mean)².
    const double centered_squares = std::max(0.0, sum_fourth_powers - sum_squares * sum_squares / count);
    const double mcse = count / (count - 1) * std::sqrt(centered_squares / ((count - 1) * count));
    return {sum_squares / (count - 1), mcse};
}

} // namespace

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "Usage: clock_excess_study N T|ideal REPLICATES SEED\n";
        return 2;
    }
    try {
        const int population = parse_integer<int>(argv[1], "N");
        const bool ideal = std::string_view(argv[2]) == "ideal";
        const int attempts = ideal ? 0 : parse_integer<int>(argv[2], "T");
        const int replicates = parse_integer<int>(argv[3], "REPLICATES");
        const auto seed = parse_integer<std::uint64_t>(argv[4], "SEED");
        if (population < 2 || population >= std::numeric_limits<int>::max() / 2 ||
            (!ideal && attempts < 1) || replicates < 2) {
            throw std::invalid_argument("Require 2 <= N < INT_MAX/2, positive T or ideal, and at least 2 replicates");
        }

        Simulator simulator(population, attempts, seed);
        const auto events = simulator.observation_events();
        std::array<std::vector<double>, 3> errors;
        for (auto& sample : errors) sample.reserve(replicates);
        for (int replicate = 0; replicate < replicates; ++replicate) {
            const auto run = simulator.run();
            for (std::size_t i = 0; i < events.size(); ++i) errors[i].push_back(run[i]);
        }

        std::cout << "N,replacement,T,horizon,seed,replicates,excess,mcse\n" << std::setprecision(10);
        for (std::size_t i = 0; i < events.size(); ++i) {
            const double horizon = static_cast<double>(events[i]) / population;
            const auto fit = estimate_variance(errors[i]);
            std::cout << population << ',' << (ideal ? "ideal" : "rw_mh") << ',';
            if (!ideal) std::cout << attempts;
            std::cout << ',' << horizon << ',' << seed << ',' << replicates << ','
                      << fit.variance - horizon << ',' << fit.mcse << '\n';
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
