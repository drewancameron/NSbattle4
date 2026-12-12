module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Tactic

/-! # Convergence of expectations under varying row laws -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction

namespace NestedSampling

private def clipReal (R : ℝ) (hR : 0 < R) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-R) (min x R))
    (continuous_const.max (continuous_id.min continuous_const)) R fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left .., max_le (by linarith) (min_le_right ..)⟩

private theorem clipReal_error (R : ℝ) (hR : 0 < R) (x : ℝ) :
    |x - clipReal R hR x| ≤ x ^ 2 / R := by
  change |x - max (-R) (min x R)| ≤ _
  rw [le_div_iff₀ hR]
  rcases le_total x (-R) with h | h
  · rw [min_eq_left (by linarith), max_eq_left h, abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ -x from by linarith) (show 0 ≤ -x - R from by linarith)]
  · rcases le_total x R with h' | h'
    · rw [min_eq_left h', max_eq_right h, sub_self, abs_zero, zero_mul]
      exact sq_nonneg _
    · rw [min_eq_right h', max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ x from by linarith) (sub_nonneg.mpr h')]

private theorem integral_clipReal_error {A : Type*} [MeasurableSpace A] {P : Measure A}
    [IsProbabilityMeasure P] {X : A → ℝ} (hm : AEMeasurable X P)
    (hi : Integrable X P) (hs : Integrable (fun a => X a ^ 2) P) {R : ℝ} (hR : 0 < R) :
    dist (∫ a, X a ∂P) (∫ a, clipReal R hR (X a) ∂P) ≤ (∫ a, X a ^ 2 ∂P) / R := by
  have hc : Integrable (fun a => clipReal R hR (X a)) P :=
    Integrable.of_bound ((clipReal R hR).continuous.measurable.comp_aemeasurable hm).aestronglyMeasurable
      ‖clipReal R hR‖ (ae_of_all _ fun a => (clipReal R hR).norm_coe_le_norm _)
  rw [dist_eq_norm, ← integral_sub hi hc, ← integral_div]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hi.sub hc).norm (hs.div_const _) ?_)
  exact fun a => clipReal_error R hR (X a)

/-- A uniform second moment bound upgrades convergence in law to convergence of
expectations for real variables, allowing a different probability space in each row. -/
theorem tendsto_integral_of_dist_and_sq_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {X : (n : ℕ) → Ω n → ℝ} {Z : A → ℝ}
    (h : TendstoInDistribution X atTop Z P Q)
    (hi : ∀ n, Integrable (X n) (P n)) (hz : Integrable Z Q)
    (hs : ∀ n, Integrable (fun a => X n a ^ 2) (P n))
    (ht : Integrable (fun a => Z a ^ 2) Q)
    {B : ℝ} (hb : ∀ n, (∫ a, X n a ^ 2 ∂P n) ≤ B) :
    Tendsto (fun n => ∫ a, X n a ∂P n) atTop (𝓝 (∫ a, Z a ∂Q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := |B| + |∫ a, Z a ^ 2 ∂Q| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let R := 4 * C / ε
  have hR : 0 < R := by dsimp [R]; positivity
  have hscale : C / R = ε / 4 := by dsimp [R]; field_simp
  have hw := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h (clipReal R hR)
  filter_upwards [Metric.tendsto_nhds.mp hw (ε / 2) (by positivity)] with n hn
  have h₁ := integral_clipReal_error (h.forall_aemeasurable n) (hi n) (hs n) hR
  have h₂ := integral_clipReal_error h.aemeasurable_limit hz ht hR
  have b₁ : (∫ a, X n a ^ 2 ∂P n) ≤ C := by
    dsimp [C]; linarith [hb n, le_abs_self B, abs_nonneg (∫ a, Z a ^ 2 ∂Q)]
  have b₂ : (∫ a, Z a ^ 2 ∂Q) ≤ C := by
    dsimp [C]; linarith [le_abs_self (∫ a, Z a ^ 2 ∂Q), abs_nonneg B]
  have := dist_triangle4 (∫ a, X n a ∂P n) (∫ a, clipReal R hR (X n a) ∂P n)
    (∫ a, clipReal R hR (Z a) ∂Q) (∫ a, Z a ∂Q)
  rw [dist_comm] at h₂
  linarith [h₁.trans ((div_le_div_of_nonneg_right b₁ hR.le).trans_eq hscale),
    h₂.trans ((div_le_div_of_nonneg_right b₂ hR.le).trans_eq hscale)]

end NestedSampling
