module

public import ParticleG3Inference
public import ParticleThresholdLog

/-! # Computing the mixed Gram matrix from logged arrays

A threshold row stores the snapshot at its own capped clearance.
A total row stores the initial mean, the family contributions scaled by N,
and the accumulated survivor-mean correction. Both retain all N founders.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d p n : ℕ} {M : Model d} {H : ℝ}

/-- The row format prevents a completed total from being treated as a cut. -/
inductive G3LogRow (n : ℕ)
  | threshold (i : Fin 4) (k : ℕ) (mean : ℝ) (counts sums control : Label n → ℝ)
  | total (initialMean : ℝ) (contributions correction : Label n → ℝ)

def G3LogRow.score (z : G3LogRow n) (a : Label n) : ℝ :=
  match z with
  | .threshold i k m counts sums control =>
    let c := loggedCoefficients n k i m
    c.1 * (counts a - control a) + c.2 * (sums a - m * control a)
  | .total m contributions correction => contributions a - m - correction a

def g3CovFromLog (Z : Fin p → G3LogRow n) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => (∑ a, (Z i).score a * (Z j).score a) / population n

theorem g3CovFromLog_posSemidef (Z : Fin p → G3LogRow n) :
    (g3CovFromLog Z).PosSemidef :=
  founderGram_posSemidef (n := n) fun i => (Z i).score

variable (S : RefreshSchedule M)

/-- Use the supplied likelihood level only for threshold entries. The
total row needs just the prefix ending at its own completed index. -/
def g3LogRow (q : Report d H) (hq : q.kind ≠ .record) (L : ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) : G3LogRow n :=
  match hk : q.kind with
  | .record => (hq hk).elim
  | .threshold i =>
    let k := likelihoodHit S H L n ω
    .threshold i k (S.liveMean n ω k q.mark) (fun a => familyLiveCount S n k a ω)
      (fun a => familyLive S n k a ω q.mark) (fun a => seedControl S n k a ω)
  | .total =>
    let k := completed n q.time
    .total (S.liveMean n ω 0 q.mark) (fun a => familyTotal S n k a ω q.mark)
      (fun a => ∑ j ∈ Finset.range k, survivorMean S n j ω q.mark *
        (familyTotal S n (j+1) a ω (fun _ => 1) - familyTotal S n j a ω (fun _ => 1)))

theorem g3ReportScore_fromLog (q : Report d H) (hq : q.kind ≠ .record) (L : ℝ)
    (hL : ∀ i, q.kind = .threshold i → M.prior.real {y | L < M.likelihood y} = r q.time)
    (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    g3ReportScore S q n a ω = (g3LogRow S q hq L n ω).score a := by
  unfold g3LogRow
  split
  · exact (hq ‹_›).elim
  · rename_i i hi
    rw [g3ReportScore_threshold S q hi,likelihoodHit_eq S (hL i hi)]
    simp only [cutScore_one]
    simp [G3LogRow.score,fittedCoefficients,hi,hitValue,loggedCoefficients,cutScore]
  · rw [g3ReportScore_total S q ‹_›]
    rfl

/-- The mass condition relates the supplied levels to the CLT coordinates.
The numerical formula takes just the row arrays, including on a miss. -/
theorem g3ReportCov_fromLog (Q : Fin p → Report d H) (hQ : ∀ i, (Q i).kind ≠ .record)
    (L : Fin p → ℝ) (hL : ∀ i j, (Q i).kind = .threshold j →
      M.prior.real {y | L i < M.likelihood y} = r (Q i).time)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    g3ReportCov S Q n ω = g3CovFromLog (fun i => g3LogRow S (Q i) (hQ i) (L i) n ω) := by
  ext i j
  unfold g3ReportCov g3CovFromLog
  simp only [g3ReportScore_fromLog S (Q i) (hQ i) (L i) (hL i),
    g3ReportScore_fromLog S (Q j) (hQ j) (L j) (hL j)]

end ParticleReview
