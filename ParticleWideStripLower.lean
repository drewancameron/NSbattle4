module

public import ParticleWideObstruction
public import ParticleGrowingMoment
import Mathlib.MeasureTheory.Function.L2Space

/-! # Lower bound on the signed prior strip for unbounded scaled widths

At every completed batch on the selected rows, the marked strip in
G4.44 dominates the positive part of the unit strip up to an error
vanishing in row L¹. The second-moment cutoff bound applies on the
complement of a fixed window. The mark is fixed before choosing the
window, the precision or the batch. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology NestedSampling
namespace ParticleReview.Growing.Wide
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem priorShift_one (M : Model d) (k : Width n) (j : ℕ) {q : ℝ} (hq : q ∈ Icc 0 1) :
    priorShift M k j q (fun _ => 1) = exp (time k j) * (q - r (time k (j+1))) := by
  have hi (a : ℝ) (ha : a ∈ Icc 0 1) :
      (∫ x, cutTest M a (fun _ => 1) x ∂M.prior) = a := by
    change (∫ x, {y | M.mass y < a}.indicator (1 : Point d → ℝ) x ∂M.prior) = a
    rw [integral_indicator_one (measurableSet_lt M.measurable_mass measurable_const),prior_mass_cut M ha]
  rw [priorShift,hi _ hq,hi _ (r_time_mem k _),r,exp_neg,inv_inv]

private theorem integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hm : MemLp Z 2 μ) {C : ℝ} (hl : lpNorm Z 2 μ ≤ C) :
    (∫ ω, (Z ω)^2 ∂μ) ≤ C^2 := by
  refine le_trans (b := (lpNorm Z 2 μ)^2) ?_ (pow_le_pow_left₀ lpNorm_nonneg hl _)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hm.aestronglyMeasurable]
  norm_num [← Real.sqrt_eq_rpow,← one_div,Real.norm_eq_abs,
    Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (Z ω))]

theorem strip_lower (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible)
    (hw : ¬ RootBound K) {H : ℝ} (hH : 0 ≤ H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Point d → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∫ x, f x ∂M.prior) ≤ δ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j < completed (K (φ i)) H,
        ∃ W : Noise M (K (φ i)) → ℝ, Integrable W (runLaw M (K (φ i))) ∧
          (∫ ω, W ω ∂runLaw M (K (φ i))) ≤ ε ∧ ∀ ω,
            let k := K (φ i)
            let q := threshold S k ω j
            let s := sqrt (population (φ i))
            max (s * priorShift M k j q (fun _ => 1)) 0 - W ω ≤ s * priorShift M k j q f := by
  obtain ⟨f,hf,hf₀,hf₁,hvol,φ,hφ,hmark⟩ := exists_asymmetric_mark M K hw hH hδ
  refine ⟨f,hf,hf₀,hf₁,hvol,φ,hφ,?_⟩
  intro ε hε
  obtain ⟨C,_,hZ⟩ := fluctuations_bound S hrev 2 (by decide) hH
  have ht : Tendsto (fun R : ℝ => (2*exp H/R)*C^2) atTop (𝓝 0) := by
    simpa using (Tendsto.const_div_atTop (𝕜 := ℝ) tendsto_id (2*exp H)).mul_const (C^2)
  obtain ⟨R,hR,hR'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually_le_const (half_pos hε))).exists
  have hhalf := (hp.comp hφ.tendsto_atTop).eventually_le_const (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [hhalf,hmark R (ε/2) (half_pos hε)] with i hk h
  intro j hj
  let k := K (φ i)
  obtain ⟨Z,hz,hm,hl,hb⟩ := hZ k hk (f := fun _ => 1) measurable_const (fun _ => by simp)
  norm_num only [Nat.cast_ofNat] at hm hl
  let c := 2*exp H/R
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨fun ω => ε/2 + c * Z ω ^ 2,(integrable_const _).add (hm.integrable_sq.const_mul _),?_,?_⟩
  · rw [integral_add (integrable_const _) (hm.integrable_sq.const_mul _),integral_const,
      probReal_univ,one_smul,integral_const_mul]
    have he := (mul_le_mul_of_nonneg_left (integral_sq_le hm hl) hc).trans hR'
    linarith only [he]
  intro ω _ q s
  have hq : q ∈ Icc (0:ℝ) 1 := threshold_mem S k ω j
  have hs : 0 ≤ s := sqrt_nonneg _
  have hj' := (time_mono k (Nat.le_succ j)).trans (time_succ_le_of_lt_completed k hj)
  have hgap : s * |q - r (time k (j+1))| ≤ Z ω := (hb ω j hj').2.1
  by_cases hsmall : Z ω ≤ R
  · have he := (abs_le.mp (h j hj q hq (hgap.trans hsmall))).1
    rw [priorShift_one M k j hq,mul_left_comm s,
      ← mul_zero (exp (time k j)),← mul_max_of_nonneg _ _ (exp_pos _).le]
    linarith only [he, mul_nonneg hc (sq_nonneg (Z ω))]
  · have hu {g : Point d → ℝ} (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1) :
        |s * priorShift M k j q g| ≤ exp H * Z ω := by
      rw [abs_mul,abs_of_nonneg hs]
      refine (mul_le_mul_of_nonneg_left (abs_priorShift_le M k j q hg bg) hs).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul (exp_le_exp.mpr hj') hgap (mul_nonneg hs (abs_nonneg _)) (exp_pos _).le
    have hu₁ := max_le ((le_abs_self _).trans (hu (g := fun _ => 1) measurable_const
      (fun _ => by simp))) (mul_nonneg (exp_pos _).le (hz ω))
    have huf := (abs_le.mp (hu hf (fun x => by rw [abs_of_nonneg (hf₀ x)]; exact hf₁ x))).1
    have he : 2*exp H * Z ω ≤ c * (Z ω)^2 := by
      rw [show c = 2*exp H/R from rfl,div_mul_eq_mul_div,le_div_iff₀ hR,mul_assoc,sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (not_le.mp hsmall).le (hz ω)) (by positivity)
    linarith only [hu₁,huf,he,hε]

end ParticleReview.Growing.Wide
