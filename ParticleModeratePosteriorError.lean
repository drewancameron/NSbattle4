module

public import ParticleModeratePosteriorExcess
public import ParticleModerateFitLimit

/-! # Removing exceptional rows in the posterior fit

For a polynomial bound of degree r on the p-th power, the exceptional
probability must be O(N^(-(r+1))). The bound can include an additional
nonnegative term of mean O(1/N).
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {p : ℕ} {M : Model d} {V C L : ℝ}
  {U : ∀ n, Noise M.toSamplerData n → ℝ}

theorem fit_remove_event (hp : 0 < p) (hm : ∀ n, Measurable (U n))
    {A : ∀ n, Set (Noise M.toSamplerData n)} (ha : ∀ n, MeasurableSet (A n))
    (hy : FitLp M (fun n => (A n)ᶜ.indicator (U n)) V p)
    {r : ℕ} (hC : 0 ≤ C)
    (hA : ∃ D : ℝ, ∀ n, (runLaw M.toSamplerData n).real (A n) ≤ D / population n^(r+1))
    (hx : ∀ n, ∃ X : Noise M.toSamplerData n → ℝ,
      Integrable X (runLaw M.toSamplerData n) ∧ (∀ ω, 0 ≤ X ω) ∧
      (∫ ω, X ω ∂runLaw M.toSamplerData n) ≤ L / population n ∧
      ∀ ω, |U n ω|^p ≤ C * population n ^ r + X ω) :
    FitLp M U V p := by
  let μ := runLaw M.toSamplerData
  let Y := fun n => (A n)ᶜ.indicator (U n)
  let Z := fun n => (A n).indicator (U n)
  obtain ⟨D,hd⟩ := hA
  have hZ (n) : MemLp (Z n) p (μ n) ∧ lpNorm (Z n) p (μ n) ^ p ≤ (D*C+L)/population n := by
    obtain ⟨X,hX,hx₀,hx',hb⟩ := hx n
    let R := (A n).indicator (fun _ => C * population n ^ r)
    have hn : 0 < population n := by unfold population; positivity
    have hR : Integrable R (μ n) := (integrable_const _).indicator (ha n)
    have hmZ : Measurable (Z n) := (hm n).indicator (ha n)
    have hV : Integrable (fun ω => |Z n ω|^p) (μ n) := by
      refine (hR.add hX).mono' (hmZ.norm.pow_const p).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),Pi.add_apply]
      by_cases hω : ω ∈ A n
      · simpa only [Z,R,indicator_of_mem hω] using hb ω
      · simp [Z,R,hω,hp.ne',hx₀]
    have hm' : MemLp (Z n) p (μ n) := by
      apply (integrable_norm_rpow_iff hmZ.aestronglyMeasurable (by positivity) (by simp)).mp
      simpa only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs] using hV
    refine ⟨hm',?_⟩
    rw [fit_power hp hm']
    apply (integral_mono hV (hR.add hX) (fun ω => ?_)).trans
    · simp only [Pi.add_apply]
      rw [integral_add hR hX,add_div]
      apply add_le_add _ hx'
      unfold R
      rw [integral_indicator_const _ (ha n),smul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (hd n) (by positivity : 0 ≤ C * population n ^ r)).trans_eq
      rw [pow_succ]
      field_simp
    · rw [Pi.add_apply]
      by_cases hω : ω ∈ A n
      · simpa only [Z,R,indicator_of_mem hω] using hb ω
      · simp [Z,R,hω,hp.ne',hx₀]
  have he (n) : U n = Y n + Z n := by
    funext ω
    by_cases hω : ω ∈ A n <;> simp [Y,Z,hω]
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n => lpNorm (Z n) p (μ n)) atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun _ ha => .of_forall fun _ => ha.trans_le lpNorm_nonneg,?_⟩
    intro ε hε
    filter_upwards [(hN.const_div_atTop (D*C+L)).eventually_lt_const (pow_pos hε p)] with n hn
    exact lt_of_pow_lt_pow_left₀ p hε.le ((hZ n).2.trans_lt hn)
  refine ⟨?_,?_⟩
  · filter_upwards [hy.1] with n hn
    rw [he]
    exact hn.add (hZ n).1
  have ht := hy.2.add hz
  rw [add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => lpNorm_nonneg) ?_ ht
  filter_upwards [hy.1] with n hn
  rw [show (fun ω => U n ω - V) = (fun ω => Y n ω - V) + Z n by
    funext ω; rw [he,Pi.add_apply,Pi.add_apply]; ring]
  exact lpNorm_add_le (hn.sub (memLp_const _)) (by exact_mod_cast hp)

end ParticleReview.Shrinking
