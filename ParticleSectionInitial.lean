module

public import ParticleSectionNoise
public import InitialEmpiricalCLT
import all InitialBirthCLT
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Initial empirical fluctuation of a direct section row

Factorisation against any sigma field revealing the initial cloud suffices
to add the birth variance. The auxiliary event space is arbitrary. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Growing
open Pool

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

def sectionInitial (π : Measure X) (f : X → ℝ) (n : ℕ) (ζ : DirectNoise X Ω n) :=
  Real.sqrt (population n) * ((∑ i, f (ζ.1 i)) / population n - ∫ x, f x ∂π)

variable (π : Measure X) (μ : Measure Ω) [IsProbabilityMeasure π] [IsProbabilityMeasure μ]

/-- The initial labels alone have the prior Gaussian limit, allowing zero variance. -/
theorem section_initial_clt {f : X → ℝ} (hf : Measurable f) (h₂ : MemLp f 2 π) :
    TendstoInDistribution (sectionInitial π f) atTop id (directLaw π μ)
      (gaussianReal 0 (variance f π).toNNReal) := by
  let P := Measure.infinitePi fun _ : ℕ => π
  let W (i : ℕ) (ω : ℕ → X) := f (ω i)
  have he (i : ℕ) : HasLaw (Function.eval i) π P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => π) i).hasLaw
  have hx (i : ℕ) : IdentDistrib (W i) f P π :=
    ((hasLaw_map hf.aemeasurable).comp (he i)).identDistrib (hasLaw_map hf.aemeasurable)
  have hind : iIndepFun W P := iIndepFun_infinitePi (fun _ => hf)
  let G := gaussianReal 0 (variance f π).toNNReal
  have hG : HasLaw id (gaussianReal 0 (variance (W 0) P).toNNReal) G := by
    rw [(hx 0).variance_eq]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hG ((hx 0).memLp_iff.mpr h₂) hind
    (fun i => (hx i).trans (hx 0).symm)
  have hblock (n : ℕ) : HasLaw (fun (ω : ℕ → X) (i : Label n) => ω i)
      (Measure.pi fun _ => π) P :=
    (prefix_preserving π (n+2)).hasLaw
  let estimate (n : ℕ) (v : Label n → X) :=
    Real.sqrt (population n) * ((∑ i, f (v i)) / population n - ∫ x, f x ∂π)
  have hm (n : ℕ) : Measurable (estimate n) :=
    (((Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).div_const _).sub_const _).const_mul _
  have hrow (n : ℕ) : HasLaw (fun ω : DirectNoise X Ω n => ω.1) (Measure.pi fun _ => π) (directLaw π μ n) :=
    measurePreserving_fst.hasLaw
  refine ⟨fun n => ((hm n).comp measurable_fst).aemeasurable, aemeasurable_id, ?_⟩
  have hlim := hclt.tendsto.comp (tendsto_add_atTop_nat 2)
  apply hlim.congr
  intro n
  apply Subtype.ext
  have hid : (fun (ω : ℕ → X) => (Real.sqrt (↑(n+2) : ℝ))⁻¹ *
      (∑ i ∈ Finset.range (n+2), W i ω - (↑(n+2) : ℝ) * ∫ w, W 0 w ∂P)) =
      fun ω => estimate n (fun i => ω i) := by
    funext ω
    dsimp [estimate]
    rw [(hx 0).integral_eq, Fin.sum_univ_eq_sum_range (fun i => f (ω i))]
    change _ = Real.sqrt (population n) * ((∑ i ∈ Finset.range (n+2), W i ω) / population n - _)
    have hN : 0 < population n := by unfold population; positivity
    rw [show (↑(n+2) : ℝ) = population n by simp [population]]
    rw [eq_comm, ← mul_right_inj' (Real.sqrt_pos.mpr hN).ne']
    simp only [← mul_assoc, Real.mul_self_sqrt hN.le, mul_inv_cancel₀ (Real.sqrt_pos.mpr hN).ne', one_mul]
    rw [mul_sub, mul_div_cancel₀ _ hN.ne']
  change P.map _ = (directLaw π μ n).map _
  rw [hid]
  exact (((hasLaw_map (hm n).aemeasurable).fun_comp (hblock n)).map_eq).trans
    (((hasLaw_map (hm n).aemeasurable).fun_comp (hrow n)).map_eq).symm


open Complex

/-- A Gaussian characteristic function factorisation against the initial
sigma field adds the two variances without a separate independence assumption. -/
theorem section_initial_add
    (m : ∀ n, MeasurableSpace (DirectNoise X Ω n))
    (hm : ∀ n, Measurable[m n] (fun ζ : DirectNoise X Ω n => ζ.1))
    {g : X → ℝ} (hg : Measurable g) (h₂ : MemLp g 2 π)
    (Y : (n : ℕ) → DirectNoise X Ω n → ℝ)
    (hY : ∀ n, AEMeasurable (Y n) (directLaw π μ n)) {v : ℝ} (hv : 0 ≤ v)
    (hstable : ∀ (A : (n : ℕ) → DirectNoise X Ω n → ℂ),
      (∀ n, Measurable[m n] (A n)) → (∀ n ω, ‖A n ω‖ ≤ 1) →
      ∀ u : ℝ, Tendsto (fun n => (∫ ω, A n ω * Complex.exp ((u * Y n ω : ℝ) * I) ∂directLaw π μ n) -
        (∫ ω, A n ω ∂directLaw π μ n) * (Real.exp (-(u^2/2)*v) : ℂ)) atTop (𝓝 0)) :
    TendstoInDistribution (Ω := DirectNoise X Ω) (m := fun _ => Prod.instMeasurableSpace)
      (fun n ζ => sectionInitial π g n ζ + Y n ζ) atTop id
      (directLaw π μ) (gaussianReal 0 (variance g π + v).toNNReal) := by
  have hX := section_initial_clt π μ hg h₂
  have hX₀ n : Measurable[m n] (sectionInitial (Ω := Ω) π g n) := by
    let stat (x : Label n → X) := Real.sqrt (population n) *
      ((∑ i, g (x i)) / population n - ∫ x, g x ∂π)
    have hs : Measurable stat := (((Finset.measurable_sum _ fun i _ =>
      hg.comp (measurable_pi_apply i)).div_const _).sub_const _).const_mul _
    exact hs.comp (hm n)
  have hXY n : AEMeasurable (fun ω => sectionInitial π g n ω + Y n ω) (directLaw π μ n) :=
    (hX.forall_aemeasurable n).add (hY n)
  apply TendstoInDistribution.of_tendsto_charFun hXY aemeasurable_id
  intro u
  let A (n : ℕ) (ω : DirectNoise X Ω n) := Complex.exp ((u * sectionInitial π g n ω : ℝ) * I)
  have hm n : Measurable[m n] (A n) := by
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp ((hX₀ n).const_mul u)).mul_const I)
  have hb n ω : ‖A n ω‖ ≤ 1 := by simp [A, Complex.norm_exp]
  have hI : Tendsto (fun n => ∫ ω, A n ω ∂directLaw π μ n) atTop
      (𝓝 (Real.exp (-(u^2/2)*variance g π) : ℂ)) := by
    simpa only [charFun_row (hX.forall_aemeasurable _) u, Measure.map_id, A,
      charFun_centered _ (variance_nonneg _ _) u] using hX.tendsto_charFun u
  have h := (hstable A hm hb u).add (hI.mul_const (Real.exp (-(u^2/2)*v) : ℂ))
  simp only [sub_add_cancel, zero_add] at h
  rw [Measure.map_id, charFun_centered _ (add_nonneg (variance_nonneg ..) hv) u]
  simp_rw [charFun_row (hXY _) u, mul_add, ofReal_add, add_mul, Complex.exp_add]
  convert h using 2
  rw [← Complex.ofReal_mul, ← Real.exp_add]

end ParticleReview.Growing
