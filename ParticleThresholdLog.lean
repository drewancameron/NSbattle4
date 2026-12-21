module

public import ParticleGenealogicalInference
public import ParticleSuccess
import FluidUniqueness

/-! # Computing the G2 matrix from a likelihood threshold and a seed log

The likelihood levels, hit indices, live means, and family counts and sums
suffice. The superlevel masses identify the statistical targets in the proof.
They are absent from the formula evaluated on a row.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H b L : ℝ}

/-- Count all deletions at or below the specified likelihood, up to the cap. -/
def likelihoodHit (H L : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :=
  ((Finset.range (completed n H)).filter fun j => M.likelihood (S.deleted n ω (j+1)) ≤ L).card

theorem likelihood_level_iff (hL : M.prior.real {y | L < M.likelihood y} = r b) (x : Point d) :
    L < M.likelihood x ↔ M.mass x < r b := by
  have hcut (z : Point d) : M.prior.real {w | M.mass w < M.mass z} = M.mass z :=
    prior_mass_cut M ⟨ENNReal.toReal_nonneg,(M.mass_lt_one _).le⟩
  rw [← hL]
  constructor
  · intro hx
    by_cases hall : ∀ y, L < M.likelihood y
    · rw [show {y | L < M.likelihood y} = univ from eq_univ_of_forall hall,probReal_univ]
      exact M.mass_lt_one _
    push Not at hall
    obtain ⟨y,hy⟩ := hall
    obtain ⟨c,hc,hcx⟩ := exists_between hx
    have hcont : Continuous M.likelihood := (((M.V_smooth.continuous.div_const 2).rpow_const
      (fun _ => Or.inr M.b_pos.le)).neg).rexp
    obtain ⟨z,hz⟩ := intermediate_value_univ y x hcont ⟨hy.trans hc.le,hcx.le⟩
    refine ((M.likelihood_lt_iff_mass_lt z x).mp (hz.trans_lt hcx)).trans_le ?_
    rw [← hcut z]
    exact measureReal_mono (fun w hw => (hc.trans_eq hz.symm).trans
      ((M.likelihood_lt_iff_mass_lt z w).mpr hw))
  · intro hx
    by_contra! h
    apply hx.not_ge
    rw [← hcut x]
    exact measureReal_mono (fun w hw => (M.likelihood_lt_iff_mass_lt x w).mp (h.trans_lt hw))

/-- Includes tied deletions and the fallback index on failure. -/
theorem likelihoodHit_eq (hL : M.prior.real {y | L < M.likelihood y} = r b)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    likelihoodHit S H L n ω = hit S H b n ω := by
  have he (j : ℕ) : M.likelihood (S.deleted n ω (j+1)) ≤ L ↔ r b ≤ S.currentMass n ω j := by
    rw [← not_lt,likelihood_level_iff hL,S.mass_deleted_succ,not_lt]
  simp only [likelihoodHit,hit,he]

theorem hitSuccess_likelihood (hL : M.prior.real {y | L < M.likelihood y} = r b)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    hitSuccess S H b n ω = true ↔ ∀ i, L < M.likelihood (S.live n ω (completed n H) i) := by
  rw [hitSuccess,decide_eq_true_iff]
  simp_rw [likelihood_level_iff hL]
  exact ⟨fun h i => (S.mass_live_le_currentMass n ω _ i).trans_lt h,
    fun h => (S.mass_deleted_succ n ω (completed n H)) ▸ h (victimLabel S n (completed n H) ω)⟩

/-- Coefficients from the event count and the measured live mean. -/
def loggedCoefficients (n j : ℕ) (i : Fin 4) (m : ℝ) : ℝ × ℝ :=
  let p := (1 - 1 / population n) ^ j
  if i = 0 then (-1,0) else if i = 1 then (p,0) else if i = 2 then (-m,1) else (0,p)

/-- A direct readout on the recorded arrays. Row i uses its own index J i
and snapshots at that index. The last argument of each array is the founder. -/
def thresholdCovFromLog (n : ℕ) (J : Fin p → ℕ) (kind : Fin p → Fin 4) (m : Fin p → ℝ)
    (counts sums : Fin p → Label n → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let c i := loggedCoefficients n (J i) (kind i) (m i)
  let X i a := (c i).1 * counts i a + (c i).2 * sums i a
  let z i := (c i).1 + (c i).2 * m i
  fun i j => (∑ a, X i a * X j a) / population n -
    (1 + min (J i / population n) (J j / population n)) * (z i * z j)

/-- The fitted G2 covariance is exactly the logged-array formula on every
run. No prior integration or fitted transition appears in that formula. -/
theorem fittedThresholdCov_fromLog (Q : Fin p → Report d H) (kind : Fin p → Fin 4)
    (L : Fin p → ℝ) (hQ : ∀ i, (Q i).kind = .threshold (kind i))
    (hL : ∀ i, M.prior.real {y | L i < M.likelihood y} = r (Q i).time)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    let J i := likelihoodHit S H (L i) n ω
    fittedThresholdCov S Q n ω = thresholdCovFromLog n J kind
      (fun i => S.liveMean n ω (J i) (Q i).mark)
      (fun i a => familyLiveCount S n (J i) a ω)
      (fun i a => familyLive S n (J i) a ω (Q i).mark) := by
  intro J
  have he (i) : J i = hit S H (Q i).time n ω := likelihoodHit_eq S (hL i) n ω
  have hc (i) : fittedCoefficients S (Q i) n ω =
      loggedCoefficients n (J i) (kind i) (S.liveMean n ω (J i) (Q i).mark) := by
    rw [he]
    simp [fittedCoefficients,hQ,loggedCoefficients,hitValue]
  have h1 (j) : S.liveMean n ω j (fun _ => 1) = 1 := by
    simp [RefreshSchedule.liveMean,Label]
    positivity
  apply Matrix.ext
  intro i j
  simp only [fittedThresholdCov,thresholdCovFromLog,hc,familyCovarianceFit,markedGram,hitTime,
    completed_grid,he,h1,familyLive_one]
  simp only [add_mul,mul_add,Finset.sum_add_distrib,← mul_assoc]
  simp only [mul_assoc, mul_left_comm (familyLiveCount S n _ _ ω),
    mul_left_comm (familyLive S n _ _ ω _), ← Finset.mul_sum]
  ring

/-- Input for the statistical target only. The event cap is strictly later
than the negative log of the prior mass above the likelihood level. -/
theorem levelTime_mem (h : r H < M.prior.real {y | L < M.likelihood y}) :
    -Real.log (M.prior.real {y | L < M.likelihood y}) ∈ Ico 0 H := by
  have hp := (Real.exp_pos _).trans h
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hp.le measureReal_le_one),?_⟩
  rw [neg_lt,Real.lt_log_iff_exp_lt hp]
  exact h

/-- Inputs are the specified likelihood levels, marks, and report types.
All entries are computed on the observed row. -/
def likelihoodCovFit (H : ℝ) (L : Fin p → ℝ) (F : Fin p → Point d → ℝ) (kind : Fin p → Fin 4)
    (n : ℕ) (ω : Noise M.toSamplerData n) :=
  let J i := likelihoodHit S H (L i) n ω
  thresholdCovFromLog n J kind (fun i => S.liveMean n ω (J i) (F i))
    (fun i a => familyLiveCount S n (J i) a ω)
    (fun i a => familyLive S n (J i) a ω (F i))

open scoped Matrix.Norms.Elementwise

/-- G2 matrix consistency directly at likelihood levels. The cap condition
involves the true prior masses even though the fit does not evaluate them. -/
theorem likelihoodCovFit_matrix (hrev : S.Reversible) (L : Fin p → ℝ)
    (hL : ∀ i, r H < M.prior.real {y | L i < M.likelihood y})
    (F : Fin p → Point d → ℝ) (hf : ∀ i, Measurable (F i))
    (bf : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C) (kind : Fin p → Fin 4) :
    let Q i := Report.threshold _ (levelTime_mem (hL i)) (F i) (hf i) (bf i) (kind i)
    let C := likelihoodCovFit S H L F kind
    RowL2 M (fun n ω => ‖C n ω - reportCov S Q‖) ∧
    RowL2 M (fun n ω => ‖C n ω - population n • actualReportCov S Q n‖) := by
  intro Q C
  have he i : M.prior.real {y | L i < M.likelihood y} = r (Q i).time := by
    change _ = Real.exp (- -Real.log _)
    rw [neg_neg,Real.exp_log ((Real.exp_pos _).trans (hL i))]
  have eq : fittedThresholdCov S Q = C :=
    funext fun n => funext fun ω => fittedThresholdCov_fromLog S Q kind L (fun _ => rfl) he n ω
  rw [← eq]
  exact fittedThresholdCov_matrix S hrev Q (fun i => ⟨kind i,rfl⟩)

end ParticleReview
