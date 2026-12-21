"""A separate, fresh stress after the first screen. Audit two predictable groups."""
from concurrent.futures import ProcessPoolExecutor
import csv
import math

import numpy as np

from .coverage import CRITICAL, SEED, MODELS, crossing_reference
from .evidence import simulate, fixture
from .genealogy import diagnostics, posterior_scores
from .genealogy_study import HERE
from .posterior_study import marks


class EnergyAudit:
    """Score the better half of survivors, with all ties at the median included."""
    def __init__(self, force):
        self.force = force
        self.wealth = np.zeros(4)
        self.log_e = []

    def __call__(self, v, seed, rng, energy):
        survivors = np.arange(len(energy)) != v
        middle = np.median(energy[survivors])
        group = survivors & (energy <= middle)
        p = group.sum() / survivors.sum()
        if self.force and rng.random() < self.force:
            seed = int(rng.choice(np.flatnonzero(group)))
        self.wealth += np.log1p(np.array([-.4,-.2,.2,.4])*(float(group[seed])-p))
        self.log_e.append(np.logaddexp.reduce(self.wealth)-math.log(4))
        return seed


def batch(job):
    name, force, start, delta = job
    model = fixture(name)
    n = 128
    values = []
    for rep in range(start, start+10):
        audit = EnergyAudit(force)
        rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence(
            [SEED, MODELS.index(name), 4, n, rep, 4+(0.,.2,.6).index(force)])))
        run = simulate(model,n,4,rng,delta=delta,_stress_parent=audit)
        z, scores = posterior_scores(run,run.stop_index,marks)
        error = z[0]-model.evidence
        se = np.linalg.norm(scores[:,0])/n
        family = diagnostics(run,run.stop_index)["log_peak"]
        values.append(dict(model=name,force=force,rep=rep,K=run.stop_index,error=error,se=se,
                           covered=int(se>0 and abs(error) <= CRITICAL*se),
                           log_energy=max(0.,max(audit.log_e)),log_family=family))
    return values


if __name__ == "__main__":
    jobs = []
    for name in MODELS:
        delta = crossing_reference(name,fixture(name),4)[1]
        jobs.extend((name,force,start,delta) for force in (0.,.2,.6) for start in range(0,250,10))
    with ProcessPoolExecutor(max_workers=4) as pool:
        rows = [r for group in pool.map(batch,jobs) for r in group]
    with (HERE/"genealogy_bias.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    for force in (0.,.2,.6):
        sample = [r for r in rows if r["force"] == force]
        covered = np.array([r["covered"] for r in sample],dtype=bool)
        for key in ("log_family","log_energy"):
            flagged = np.array([r[key] >= math.log(20) for r in sample])
            print(force,key,"alarms",flagged.sum(),"covered",covered.sum(),
                  "quiet misses",(~flagged & ~covered).sum(),"covered alarms",(flagged & covered).sum())
