module

public import ParticleConullPathBase

/-! # Actual bias and covariance from path moments on general rows

Interpolate the unscaled statistics first. The deterministic centre changes
by at most a constant times the mesh, uniformly over the closed interval.
The covariance does not depend on the choice of deterministic centering. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
namespace ParticleReview.Conull
variable {a : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {B H : ℝ}

def ScaleLimits (μ : ∀ n, Measure (Ω n)) (B : ℝ) (D : ℝ → Fin a → ℝ)
    (K : ℝ → Fin a → ℝ → Fin a → ℝ)
    (X : ∀ n, Ω n → ℝ → Fin a → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval B, ∀ i,
    Real.sqrt (population n) * |(∫ ω, X n ω t i ∂μ n) - D t i| < ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval B, ∀ i j,
    |population n * covariance (fun ω => X n ω s i) (fun ω => X n ω t j)
      (μ n) - K s i t j| < ε)

variable {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]

/-- The exact deterministic centre may depend on the row, as it does when
interpolating the physical observations before centring. -/
private theorem scale_of_moments
    (X : (n : ℕ) → Ω n → ℝ → Fin a → ℝ)
    (D : ℕ → ℝ → Fin a → ℝ) {K : ℝ → Fin a → ℝ → Fin a → ℝ}
    {Q : ProbabilityMeasure (LimitPaths H (Fin a))}
    (h : ProjectedPathMoments H μ
      (fun n ω t i => Real.sqrt (population n) * (X n ω t i - D n t i)) Q K) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) * |(∫ ω, X n ω t i ∂μ n) - D n t i| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population n * covariance (fun ω => X n ω s i) (fun ω => X n ω t j)
        (μ n) - K s i t j| < ε) := by
  let Y := fun n ω t i => Real.sqrt (population n) * (X n ω t i - D n t i)
  have hY (n : ℕ) (t : ClockInterval H) (i : Fin a) :
      MemLp (fun ω => Y n ω t i) 2 (μ n) := by
    have h1 : Integrable (fun ω => Y n ω t i) (μ n) := by
      simpa [coordinateProduct,Y] using (h.mixed 1 (fun _ => t) (fun _ => i)).1 n
    apply (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr
    simpa [coordinateProduct,Y] using (h.mixed 2 (fun _ => t) (fun _ => i)).1 n
  have hX (n : ℕ) (t : ClockInterval H) (i : Fin a) :
      MemLp (fun ω => X n ω t i) 2 (μ n) := by
    have hN : 0 < population n := by unfold population; positivity
    convert ((hY n t i).const_mul (Real.sqrt (population n))⁻¹).add
      (memLp_const (D n t i)) using 1
    funext ω
    simp [Pi.add_apply,Y,(Real.sqrt_pos.mpr hN).ne']
  constructor
  · intro ε hε
    filter_upwards [h.uniformMean ε hε] with n hn t i
    have hx := (hX n t i).integrable (by norm_num)
    simpa only [integral_const_mul, integral_sub hx (integrable_const _), integral_const,
      probReal_univ, one_smul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using hn t i
  · intro ε hε
    filter_upwards [h.uniformCov ε hε] with n hn s t i j
    have hN : 0 ≤ population n := by unfold population; positivity
    have hcov : |covEntry (μ n) (Y n) s i t j - K s i t j| < ε := hn s t i j
    dsimp only [covEntry] at hcov
    have he := covariance_eq_sub (hY n s i) (hY n t j)
    simp only [Pi.mul_apply] at he
    rw [← he] at hcov
    simpa only [Y, covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_const_left ((hX n s i).integrable (by norm_num)),
      covariance_sub_const_right ((hX n t j).integrable (by norm_num)),
      ← mul_assoc, Real.mul_self_sqrt hN] using hcov

theorem PathLimit.scale
    (X : ∀ n, Ω n → ℝ → Fin a → ℝ) (D : ℝ → Fin a → ℝ)
    {K : ℝ → Fin a → ℝ → Fin a → ℝ} {Q : ProbabilityMeasure (LimitPaths B (Fin a))}
    (h : PathLimit μ B
      (fun n ω t i => Real.sqrt (population n) * (X n ω t i - D t i)) K Q)
    (hd : ∀ i, ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ClockInterval B, dist (D s i) (D t i) ≤ L * dist s t) :
    ScaleLimits μ B D K X ∧
    ScaleLimits μ B D K (fun n ω => polygon B (n+2) (X n ω)) := by
  refine ⟨scale_of_moments X (fun _ => D) h.rawMoments,?_⟩
  have he : (fun n (ω : Ω n) => polygon B (n+2)
      (fun t i => Real.sqrt (population n) * (X n ω t i - D t i))) =
      fun n ω t i => Real.sqrt (population n) *
        (polygon B (n+2) (X n ω) t i - polygon B (n+2) D t i) := by
    funext n ω t i
    unfold polygon
    split <;> ring
  have hp := h.polygonMoments
  rw [he] at hp
  obtain ⟨hb,hc⟩ := scale_of_moments
    (fun n ω => polygon B (n+2) (X n ω)) (fun n => polygon B (n+2) D) hp
  refine ⟨?_,hc⟩
  intro ε hε
  choose L hL hl using hd
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [hb _ (half_pos hε),eventually_all.mpr fun i =>
    ((Real.tendsto_sqrt_atTop.comp hn).const_div_atTop (L i)).eventually_lt_const (half_pos hε)]
      with n h₁ h₂ t i
  have hN : 0 < population n := by unfold population; positivity
  have hdist : dist (polygon B (n+2) D t i) (D t i) ≤ L i * (1 / population n) := by
    apply dist_polygon_le_of_nearby (by omega)
    intro u hu
    exact (hl i u t).trans (mul_le_mul_of_nonneg_left (by simpa [population] using hu) (hL i))
  have hgap : Real.sqrt (population n) * |polygon B (n+2) D t i - D t i| < ε/2 := by
    rw [← Real.dist_eq]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg _))
    apply lt_of_eq_of_lt _ (h₂ i)
    have hs := Real.sqrt_pos.mpr hN
    simp only [Function.comp_apply]
    field_simp
    rw [Real.sq_sqrt hN.le,mul_comm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (abs_sub_le _ (polygon B (n+2) D t i) _) (Real.sqrt_nonneg _)) ?_
  rw [mul_add]
  exact (add_lt_add (h₁ t i) hgap).trans_eq (add_halves ε)

end ParticleReview.Conull
