"""G3 replay from pre-birth parent slots. All covariance matrices are on root-N scale."""

from dataclasses import dataclass
import math

import numpy as np

if __package__:
    from .evidence import _natural
else:
    from evidence import _natural


def _prefix(run, k):
    k = _natural(k, 0, "event")
    if k > len(run.victims):
        raise ValueError("prefix extends past recorded events")
    if k and run.parents is None:
        raise ValueError("missing parent log, rerun simulation with the original seed")
    return k


def _indices(run, k):
    """One row per recorded site, indexed by its birth, including initial sites."""
    n = len(run.initial)
    live = np.arange(n)
    founder = np.empty(n + k, dtype=np.intp)
    founder[:n] = live
    deleted = np.empty(k, dtype=np.intp)
    for j, v in enumerate(run.victims[:k]):
        deleted[j] = live[v]
        founder[n+j] = founder[live[run.parents[j]]]
        live[v] = n+j
    return founder, deleted, live


def _marks(values, size):
    x = np.asarray(values, dtype=float)
    if x.ndim != 2 or len(x) != size or not np.isfinite(x).all():
        raise ValueError("expected finite mark columns on initial sites followed by births")
    return x


@dataclass(frozen=True)
class Scores:
    totals: np.ndarray
    total_scores: np.ndarray
    counts: np.ndarray
    sums: np.ndarray
    control: np.ndarray

    @property
    def cut_scores(self):
        return self.sums - self.control[:, None] * (self.sums.sum(axis=0) / len(self.counts))


def replay(run, k, values):
    """Compute all founder scores in O((N+k) * marks) work, including extinct founders.

    For each site, the survivor term applies from just after its birth until
    just before its deletion. Sum those intervals by differencing prefix sums
    of width times survivor mean. No dense family update occurs at an event.
    """
    k = _prefix(run, k)
    n = len(run.initial)
    x = _marks(values, n+k)
    founder, deleted, live = _indices(run, k)
    counts = np.bincount(founder[live], minlength=n)
    sums = np.zeros((n, x.shape[1]))
    np.add.at(sums, founder[live], x[live])

    # Translation invariance makes constant columns exactly zero, even in floating point.
    y = x - x[0]
    old, new = y[deleted], y[n:]
    times = np.arange(k+1) / n
    mass = np.exp(-times)
    width = mass[:-1] * -math.expm1(-1/n)
    totals = x[0] + width @ old + mass[-1] * y[live].mean(axis=0)
    before = np.vstack([y[:n].sum(axis=0), new-old]).cumsum(axis=0)[:-1]
    survivor_mean = (before - old) / (n-1)
    prefix = np.vstack([np.zeros(y.shape[1]), width[:, None] * survivor_mean]).cumsum(axis=0)
    start = np.zeros(n+k, dtype=np.intp)
    start[n:] = np.arange(1, k+1)
    end = np.full(n+k, k, dtype=np.intp)
    end[deleted] = np.arange(k)

    # A^g - initial mean - sum m^- dA^1. Gather the dead, live and
    # correction terms by site, then reduce to initial founders only once.
    parts = prefix[end] - prefix[start]
    parts[deleted] += (n*width)[:, None]*old - (n*width-mass[:-1])[:, None]*survivor_mean
    parts[n:] -= mass[1:, None]*survivor_mean
    parts[live] += mass[-1] * y[live]
    score = np.zeros_like(sums)
    np.add.at(score, founder, parts)
    score -= y[:n].mean(axis=0)
    # One initial control per founder, plus births, minus survivor exposure.
    control = np.bincount(founder, weights=1-(end-start)/(n-1), minlength=n)
    return Scores(totals, score, counts, sums, control)


def posterior_scores(run, k, observables):
    """Return estimates and joint scores ordered as evidence then posterior means."""
    k = _prefix(run, k)
    sites = np.concatenate([run.initial, run.births[:k]])
    values = _marks(observables(sites), len(sites))
    likelihood = np.array([run.model.likelihood_value(x) for x in sites])
    fit = replay(run, k, np.column_stack([likelihood, likelihood[:, None]*values]))
    z = fit.totals[0]
    if z <= 0 or not np.isfinite(fit.totals).all():
        raise FloatingPointError("nonpositive evidence or nonfinite totals")
    means = fit.totals[1:] / z
    score = fit.total_scores
    return np.r_[z, means], np.column_stack([score[:, 0], (score[:, 1:] - score[:, :1]*means)/z])


def threshold(run, cap, level, mark):
    """Capped strict clearance, product survival, conditional mean and marked mass.

    Returns index, success, estimates, G2 fit and G3 scores in that order.
    """
    cap = _prefix(run, cap)
    if not math.isfinite(level):
        raise ValueError("expected finite level")
    n = len(run.initial)
    sites = np.concatenate([run.initial, run.births[:cap]])
    likelihood = np.array([run.model.likelihood_value(x) for x in sites])
    _, deleted, live = _indices(run, cap)
    k = int(np.count_nonzero(likelihood[deleted] <= level))
    success = bool(np.all(likelihood[live] > level))
    x = np.asarray(mark(sites[:n+k]))
    if x.shape != (n+k,):
        raise ValueError("threshold requires one mark")
    fit = replay(run, k, x[:, None])
    f = fit.sums[:, 0]
    m, p = f.sum()/n, (1-1/n)**k
    c = fit.counts
    raw = np.column_stack([-c, p*c, f-m*c, p*f])
    z = np.array([-1., p, 0., p*m])
    g2 = raw.T @ raw/n - (1+k/n)*np.outer(z, z)
    return k, success, np.array([k/n, p, m, p*m]), g2, raw - fit.control[:, None]*z


def concentration(scores):
    """Largest variance share, effective number of founders and a zero-fit flag by contrast."""
    v = np.square(scores)
    denom = v.sum(axis=0)
    p = v / np.where(denom > 0, denom, 1.)
    effective = 1 / np.where(denom > 0, (p*p).sum(axis=0), np.inf)
    return p.max(axis=0), effective, denom == 0


def diagnostics(run, k):
    """Separate audit pass. Rank and tie checks scan the cloud, outside the sparse fit."""
    k = _prefix(run, k)
    n = len(run.initial)
    sites = np.concatenate([run.initial, run.births[:k]])
    energy = run.model.potential(sites)
    live = np.arange(n)
    family = np.arange(n)
    count = np.ones(n, dtype=int)
    bets = np.array([-.9, -.5, .5, .9])
    wealth = np.zeros(len(bets))
    peak = ties = copies = ranks = jumps = 0.
    for j, v in enumerate(run.victims[:k]):
        # The victim is known. Break survivor count ties by smallest founder.
        count[family[v]] -= 1
        group = count.argmax()
        share = count[group] / (n-1)
        parent = run.parents[j]
        a = family[parent]
        wealth += np.log1p(bets * (float(a == group) - share))
        peak = max(peak, np.logaddexp.reduce(wealth) - math.log(len(bets)))
        ties += np.count_nonzero(energy[live] == energy[live[v]]) > 1
        jump = np.linalg.norm(sites[n+j] - sites[live[parent]])
        copies += jump == 0
        jumps += jump
        family[v] = a
        count[a] += 1
        live[v] = n+j
        e = energy[live]
        ranks += (np.count_nonzero(e < energy[n+j]) +
                  .5*(np.count_nonzero(e == energy[n+j])-1))/(n-1)
    descendants = np.ones(n, dtype=int)
    profile = []
    end = k
    for start in (3*k//4, k//2, k//4, 0):
        for j in range(end-1, start-1, -1):
            v = run.victims[j]
            descendants[run.parents[j]] += descendants[v]
            descendants[v] = 0
        profile.append(int(np.count_nonzero(descendants)))
        end = start
    events = max(1, k)
    return dict(founders=profile[3], reset25=profile[2], reset50=profile[1], reset75=profile[0],
                largest=count.max()/n, copy=copies/events, tie=ties/events,
                moved=None if run.accepted is None else np.count_nonzero(run.accepted[:k])/events,
                midrank=ranks/events, jump=jumps/events, log_peak=peak)
