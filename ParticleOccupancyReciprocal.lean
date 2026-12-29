module

public import ParticleOccupancyReciprocalWeight

/-! # Clearance from live labels on a prefix event

The estimate retains the probability of the prefix. Its exponential
penalty depends only on an upper bound for the accumulated cutoff on the
paths being counted. No independence of these events is required. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Real
namespace ParticleReview.Shrinking
open Reciprocal
variable {d : ℕ} {M : Model d} {C : ℝ}

theorem WalkBound.reciprocal_bound (hC : WalkBound M C)
    {n j k : ℕ} {a m D : ℝ} {E : Set (Noise M.toSamplerData n)}
    (hj : j ≤ k) (hm : 2 ≤ m) (hE : MeasurableSet[deletionSigma M.toSamplerData n j] E)
    (hc : ∀ ω ∈ E, m ≤ strictCount M a n ω j) :
    (runLaw M.toSamplerData n).real {ω | ω ∈ E ∧ a ≤ currentMass M n ω k ∧
      (∑ i ∈ Finset.Ico j k, currentMass M n ω i / population n) ≤ D} ≤
    (runLaw M.toSamplerData n).real E * (population n / (m-1)) *
      exp (-((k:ℝ)-j) / population n + C*D) := by
  let μ := runLaw M.toSamplerData n
  let Y := process M a C n j k
  let b := ((k:ℝ)-j) / population n - C*D
  have hN : 0 < population n := by unfold population; positivity
  have he := ((deletionSigma_le_completed_succ M.toSamplerData n j).trans
    ((completedFiltration M.toSamplerData n).le _)) _ hE
  have hn (ω) : 0 ≤ E.indicator Y ω := indicator_nonneg (fun _ _ => process_nonneg ..) ω
  have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hn)
    ((process_integrable hC a n j k).indicator he) (exp b / population n)
  rw [integral_indicator he] at ht
  have hu := ht.trans (process_integral hC hj hm hE hc)
  refine (measureReal_mono (μ := μ) (s₂ := {ω | exp b / population n ≤ E.indicator Y ω})
    ?_).trans ?_
  · rintro ω ⟨hω,hq,hd⟩
    change exp b / population n ≤ E.indicator Y ω
    rw [indicator_of_mem hω]
    have hw : exp b ≤ weight M C n j k ω :=
      exp_le_exp.mpr (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hd hC.pos.le))
    have hv : 1 / population n ≤ value M a n k ω := by
      rw [value,ite_eq_left hq]
      exact one_div_le_one_div_of_le (by positivity)
        (max_le (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
          ((sub_le_self _ zero_le_one).trans (strictCount_le ..)))
    rw [← mul_one_div]
    exact mul_le_mul hw hv (by positivity) (exp_nonneg _)
  · rw [show -((k:ℝ)-j) / population n + C*D = -b by unfold b; ring,exp_neg,
      ← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm,← div_le_div_iff_of_pos_right hN]
    rw [div_mul_eq_mul_div] at hu
    exact hu.trans_eq (by field_simp)

/-- A single positive constant works for all rank cuts, deterministic
indices and prefix events, including events involving the fresh order. -/
theorem gaussian_reciprocal_bound (M : Model d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n j k : ℕ} {a m D : ℝ} {E : Set (Noise M.toSamplerData n)},
      j ≤ k → 2 ≤ m → MeasurableSet[deletionSigma M.toSamplerData n j] E →
      (∀ ω ∈ E, m ≤ strictCount M a n ω j) →
      (runLaw M.toSamplerData n).real {ω | ω ∈ E ∧ a ≤ currentMass M n ω k ∧
        (∑ i ∈ Finset.Ico j k, currentMass M n ω i / population n) ≤ D} ≤
      (runLaw M.toSamplerData n).real E * (population n / (m-1)) *
        exp (-((k:ℝ)-j) / population n + C*D) := by
  obtain ⟨C,hC⟩ := walkBound_exists M
  exact ⟨C,hC.pos,fun hj hm hE hc => hC.reciprocal_bound hj hm hE hc⟩

end ParticleReview.Shrinking
