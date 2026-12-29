module

public import ParticleGrowingComparisonEquation
public import ParticleGrowingNoiseMoment
public import RecordVolterraLimit
import all RefreshComparison

/-! # Backward comparison on the growing-batch row

G2T.56–59 and G4.60–65. Iterate the scalar norm inequality, fixing a
deterministic Borel mark at each stage before taking the population
limit. No common exceptional set of times over marks is required. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem error_bound (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n t, t ∈ Icc 0 H →
      ∀ {f : Point d → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
      lpNorm (fun ω => recordComparisonError S (K n) ω t f) 2 (runLaw M (K n)) ∈ Icc 0 (L*C) := by
  obtain ⟨L,hL,hX⟩ := polygon_moment S K hp hrev hH
  refine ⟨L + Real.sqrt ((1+H)*Real.exp (4*H)), by positivity, ?_⟩
  intro n t ht f hf C hb
  let μ := runLaw M (K n)
  let Y := backwardNoise S t f (K n)
  have hC := (abs_nonneg _).trans (hb 0)
  obtain ⟨hm,hbX⟩ := hX n t ht hf hb
  have hYm : Measurable Y := measurable_backwardNoise_param S (K n) measurable_id measurable_const
    (f := fun _ => f) (hf.comp measurable_snd)
  have hY : lpNorm Y 2 μ ≤ Real.sqrt ((1+H)*Real.exp (4*H))*C := by
    apply (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp
    rw [lpNorm_two_sq_eq_integral_sq μ hYm, mul_pow, Real.sq_sqrt (by positivity)]
    exact integral_backwardNoise_sq_le S ht hf hb (K n)
  refine ⟨lpNorm_nonneg, ?_⟩
  rw [add_mul]
  exact (lpNorm_sub_le (g := Y) hm (by norm_num)).trans (add_le_add hbX hY)

/-- Comparison at every deterministic terminal time, including both endpoints. -/
theorem Wide.recordComparisonError_tendsto_of_local (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0))
    (hrev : S.Reversible) {H : ℝ}
    (hlocal : ∀ {g : Point d → ℝ}, Measurable g → ∀ {B : ℝ}, (∀ x, |g x| ≤ B) →
      LocalDriftConvergence S K H g)
    {t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError S (K n) ω t f) 2
      (runLaw M (K n))) atTop (𝓝 0) := by
  obtain ⟨L,hL,hE⟩ := error_bound S K hp hrev (ht.1.trans ht.2)
  let E n v g := lpNorm (fun ω => recordComparisonError S (K n) ω v g) 2 (runLaw M (K n))
  let A := refreshBackwardGenerator M S.moves
  refine recordVolterraLimit hL E A (fun s hs => generator_properties S s hs.1) hE ?_ ht hf hb
  intro u hu g hg B bg
  let F n s ω := recordComparisonError S (K n) ω s (A s g)
  let U := Ioo (0:ℝ) u
  let μ n := runLaw M (K n)
  have hA : Measurable (fun p : U × Point d => A p.1 g p.2) :=
    measurable_refreshOrderedResponse_param M S.moves S.markov_moves
      (k := 1) (u := fun (s : U) (_ : Fin 1) => (s:ℝ)) (fun _ => measurable_subtype_coe)
      (fun s _ => s.2.1) (f := fun _ => g) (hg.comp measurable_snd)
  have hm n : Measurable (fun p : U × Noise M (K n) => F n p.1 p.2) := by
    let Ω := Noise M (K n)
    have hs : Measurable (fun p : U × Ω => (p.1:ℝ)) := measurable_subtype_coe.comp measurable_fst
    have hG : Measurable (Function.uncurry (fun p : U × Ω => A p.1 g)) :=
      hA.comp (measurable_fst.fst.prodMk measurable_snd)
    exact (measurable_polygon_param S (K n) measurable_snd hs hG).sub
      (measurable_backwardNoise_param S (K n) measurable_snd hs hG)
  let T n := 2*Real.sqrt (population n)*(1+H)
  have hbd n s (hs : s ∈ U) (ω) : |F n s ω| ≤ T n*(2*B) +
      (width (K n) : ℝ) / Real.sqrt (population n) * (2*(2*B)) + T n*(2*B*Real.exp (2*H)) := by
    obtain ⟨hma,hba⟩ := generator_properties S s hs.1 hg bg
    have hsH : s ∈ Icc 0 H := ⟨hs.1.le, hs.2.le.trans hu.2⟩
    exact (abs_sub ..).trans (add_le_add (abs_polygon_le S (K n) ω hsH hma hba)
      (abs_backwardNoise_le S (K n) ω hsH hba))
  have hloc : LocalDriftConvergence S K u g :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hu.2) (hlocal hg bg)
  refine ⟨fun n => integrableOn_lpNorm_two_section volume (μ n) measurableSet_Ioo
    (by simp) (F n) (hm n) (hbd n), _, Wide.recordComparisonResidual_tendsto_of_local S K hp hrev hu.1 hg bg hloc, ?_⟩
  intro n
  let R ω := recordComparisonResidual S (K n) ω u g
  let I ω := ∫ s in U, F n s ω
  have he : (fun ω => recordComparisonError S (K n) ω u g) = I + R := by
    funext ω
    rw [Pi.add_apply, add_comm]
    simpa only [intervalIntegral.integral_of_le hu.1,integral_Ioc_eq_integral_Ioo,R,I,F,U,A] using
      recordComparisonError_eq S (K n) ω hu.1 hg bg
  change lpNorm (fun ω => recordComparisonError S (K n) ω u g) 2 (μ n) ≤ _
  rw [he, add_comm (lpNorm R 2 (μ n))]
  exact (lpNorm_add_le (RefreshSchedule.integral_memLp (μ n) (F n) (hm n) (hbd n)) (by norm_num)).trans
    (add_le_add (lpNorm_setIntegral_le_setIntegral_lpNorm volume (μ n) measurableSet_Ioo
      (by simp) (F n) (hm n) (hbd n)) le_rfl)

theorem recordComparisonError_tendsto_of_local (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (hrev : S.Reversible) {H : ℝ}
    (hlocal : ∀ {g : Point d → ℝ}, Measurable g → ∀ {B : ℝ}, (∀ x, |g x| ≤ B) →
      LocalDriftConvergence S K H g)
    {t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError S (K n) ω t f) 2
      (runLaw M (K n))) atTop (𝓝 0) :=
  Wide.recordComparisonError_tendsto_of_local S K (fraction_tendsto K hw) hrev hlocal ht hf hb

end ParticleReview.Growing
