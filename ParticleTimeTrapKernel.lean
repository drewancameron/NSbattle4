module

public import EvidenceTransitionQuadrature
import EvidenceCompactQuadrature
import all ParticleLateRareMinor

/-! # One Gaussian replacement between two high-density regions

Write H for the density scale. At a seed in A the probability of
leaving A is at most C/H. If all destinations in B are strictly
better than the victim, a proposal density floor and the upper bound
on both prior densities give a lower bound c π(B)/H on entering B.
The estimates hold for every choice of seed and victim in A.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {A B : Set (Point d)} {x : Point d}

private theorem time_trap_move_bound (x y : Point d) :
    |priorMoveFactor M M.toSamplerData.proposalDensity x y| ≤
      (M.toSamplerData.proposalDensityBound : ℝ) / M.p x :=
  abs_priorMoveFactor_le M (fun e =>
    (abs_of_nonneg (M.toSamplerData.proposalDensity_nonneg e)).trans_le
      (M.toSamplerData.proposalDensity_le e)) x y

private theorem time_trap_kernel_form (hT : M.T = 1) (hA : MeasurableSet A) (q : ℝ)
    (x : Point d) :
    let f := A.indicator (fun _ => (1:ℝ))
    replacementTest M q f x = f x + ∫ y, cutTest M q
      (fun y => priorMoveFactor M M.toSamplerData.proposalDensity x y * (f y - f x)) y ∂M.prior := by
  intro f
  rw [replacementTest,hT,Function.iterate_one]
  exact attemptTest_eq_prior_quadrature M M.toSamplerData.measurable_proposalDensity
    M.toSamplerData.proposalDensity_nonneg M.toSamplerData.proposal_eq_withDensity q x
    (measurable_const.indicator hA) (B := 1) (fun y => by by_cases hy : y ∈ A <;> simp [f,hy])

private theorem time_trap_stay (hT : M.T = 1) (hA : MeasurableSet A)
    (q : ℝ) (hx : x ∈ A) :
    1 - (M.toSamplerData.proposalDensityBound : ℝ) / M.p x ≤
      replacementTest M q (A.indicator (fun _ => 1)) x := by
  let w := priorMoveFactor M M.toSamplerData.proposalDensity x
  let f := A.indicator (fun _ => (1:ℝ))
  let g := cutTest M q (fun y => w y * (f y - 1))
  let D := (M.toSamplerData.proposalDensityBound : ℝ) / M.p x
  have hD : 0 ≤ D := div_nonneg (NNReal.coe_nonneg _) (M.p_pos x).le
  have hb (y) : ‖g y‖ ≤ D := by
    rw [Real.norm_eq_abs]
    unfold g cutTest
    split
    · by_cases hy : y ∈ A
      · simpa [f,hy] using hD
      · simpa [f,hy] using time_trap_move_bound M x y
    · simpa using hD
  have hi : |∫ y, g y ∂M.prior| ≤ D := by
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le (μ := M.prior) (f := g)
      (integrable_const D) (ae_of_all _ hb)
  rw [time_trap_kernel_form M hT hA q x,indicator_of_mem hx]
  change 1 - D ≤ 1 + ∫ y, g y ∂M.prior
  linarith only [(abs_le.mp hi).1]

private theorem time_trap_entry (hT : M.T = 1) (hB : MeasurableSet B) (q : ℝ)
    (hx : x ∉ B) (hq : ∀ y ∈ B, M.mass y < q) {b : ℝ}
    (hb : ∀ y ∈ B, b ≤ priorMoveFactor M M.toSamplerData.proposalDensity x y) :
    b * M.prior.real B ≤ replacementTest M q (B.indicator (fun _ => 1)) x := by
  let w := priorMoveFactor M M.toSamplerData.proposalDensity x
  have hi : Integrable w M.prior := .of_bound
    (measurable_priorMoveFactor M M.toSamplerData.measurable_proposalDensity x).aestronglyMeasurable
    _ (ae_of_all _ (time_trap_move_bound M x))
  have he : cutTest M q (fun y => w y * (B.indicator (fun _ => 1) y - 0)) = B.indicator w := by
    funext y
    by_cases hy : y ∈ B
    · simp [cutTest,hy,hq y hy]
    · simp [cutTest,hy]
  rw [time_trap_kernel_form M hT hB q x,indicator_of_notMem hx,zero_add]
  change _ ≤ ∫ y, cutTest M q (fun y => w y * (B.indicator (fun _ => 1) y - 0)) y ∂M.prior
  rw [he,integral_indicator hB]
  refine le_trans ?_ (setIntegral_mono_on (f := fun _ => b)
    integrableOn_const hi.integrableOn hB hb)
  rw [setIntegral_const,smul_eq_mul,mul_comm]

/-- The constants depend on the model and the density comparison
constants alone. The strict test refers to the actual victim z. -/
theorem time_trap_kernel (hT : M.T = 1) {L U : ℝ} (hL : 0 < L) (hU : 0 < U) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (H : ℝ) (A B : Set (Point d)),
      0 < H → MeasurableSet A → MeasurableSet B →
      (∀ x ∈ A, L*H ≤ M.p x ∧ M.p x ≤ U*H) →
      (∀ y ∈ B, M.p y ≤ U*H) →
      (∀ x ∈ A, ∀ y ∈ B, ‖y-x‖ ≤ 2 ∧ M.likelihood x < M.likelihood y) →
      (∀ x ∈ A, ∀ z ∈ A, 1-C/H ≤ replacementTest M (M.mass z) (A.indicator (fun _ => 1)) x) ∧
      (∀ x ∈ A, ∀ z ∈ A, c*M.prior.real B/H ≤
        replacementTest M (M.mass z) (B.indicator (fun _ => 1)) x) := by
  let D := M.toSamplerData
  let Q := (D.proposalDensityBound : ℝ)
  have hQ : 0 < Q := (density_pos D 0).trans_le (D.proposalDensity_le 0)
  obtain ⟨e,_,he⟩ := (isCompact_closedBall (0 : Point d) 2).exists_isMinOn
    (nonempty_closedBall.mpr zero_le_two) D.continuous_proposalDensity.continuousOn
  have hP := density_pos D e
  refine ⟨Q/L,D.proposalDensity e/U,div_pos hQ hL,div_pos hP hU,?_⟩
  intro H A B hH hA hB ha hb hs
  constructor
  · intro x hx z _
    refine le_trans ?_ (time_trap_stay M hT hA (M.mass z) hx)
    rw [div_div]
    exact sub_le_sub_left (div_le_div_of_nonneg_left hQ.le (mul_pos hL hH) (ha x hx).1) _
  intro x hx z hz
  have hxb : x ∉ B := fun hn => (hs x hx x hn).2.false
  have hq (y) (hy : y ∈ B) : M.mass y < M.mass z :=
    (M.likelihood_lt_iff_mass_lt z y).mp (hs z hz y hy).2
  rw [mul_div_right_comm]
  refine time_trap_entry M hT hB _ hxb hq ?_
  intro y hy
  have hdist : y - x ∈ closedBall (0 : Point d) 2 := by
    rw [mem_closedBall,dist_zero_right]
    exact (hs x hx y hy).1
  rw [div_div,priorMoveFactor]
  exact (div_le_div_of_nonneg_left hP.le ((M.p_pos x).trans_le (le_max_left ..))
    (max_le (ha x hx).2 (hb y hy))).trans
      (div_le_div_of_nonneg_right (he hdist) ((M.p_pos x).le.trans (le_max_left ..)))

end ParticleReview.Shrinking
