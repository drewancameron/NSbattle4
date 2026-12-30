module

public import ParticleSectionMeanSquareInitial
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Second moment of the projection at a deterministic horizon

The history before each birth includes the entire initial sample. Hence the
new innovation is orthogonal to the previous projection. Summing the second
moments leaves an array of predictable variances. Their integrated error
is controlled before passing to the right-endpoint quadrature.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
open Real (sqrt)
namespace ParticleReview.Growing
open Pool

private theorem projection_moments {U : Type} [m : MeasurableSpace U] (ρ : Measure U)
    [IsProbabilityMeasure ρ] (ℱ : Filtration ℕ m) (A : U → ℝ) (Y : ℕ → U → ℝ)
    (hA : Measurable[ℱ 0] A) (ha : MemLp A 2 ρ) (h0 : (∫ u, A u ∂ρ) = 0)
    (hm : ∀ j, Measurable[ℱ (j+1)] (Y j)) (hy : ∀ j, MemLp (Y j) 2 ρ)
    (hc : ∀ j, ρ[Y j | ℱ j] =ᵐ[ρ] 0) (c : ℝ) (k : ℕ) :
    let P := fun u => A u + (∑ j ∈ Finset.range k, Y j u) / c
    MemLp P 2 ρ ∧ (∫ u, P u ∂ρ) = 0 ∧ (∫ u, P u ^ 2 ∂ρ) =
      (∫ u, A u ^ 2 ∂ρ) + (∑ j ∈ Finset.range k, ∫ u, Y j u ^ 2 ∂ρ) / c ^ 2 := by
  let X (k : ℕ) (u : U) := A u + (∑ j ∈ Finset.range k, Y j u) / c
  have hx (k) : Measurable[ℱ k] (X k) :=
    (hA.mono (ℱ.mono (Nat.zero_le _)) le_rfl).add ((Finset.measurable_fun_sum _ fun j hj =>
      (hm j).mono (ℱ.mono (Finset.mem_range.mp hj)) le_rfl).div_const _)
  have hi (k) : MemLp (X k) 2 ρ := by
    have hs := memLp_finsetSum (Finset.range k) (fun j _ => hy j)
    simpa only [X,div_eq_mul_inv,Pi.add_def] using ha.add (hs.mul_const c⁻¹)
  refine ⟨hi k,?_⟩
  change (∫ u, X k u ∂ρ) = 0 ∧ (∫ u, X k u ^ 2 ∂ρ) = _
  induction k with
  | zero => simp [X,h0]
  | succ k ih =>
    have hY := (hy k).integrable (by norm_num)
    have he : (∫ u, Y k u ∂ρ) = 0 :=
      (integral_condExp (ℱ.le k) (f := Y k)).symm.trans
        ((integral_congr_ae (hc k)).trans (by simp))
    have hprod : Integrable (X k * Y k) ρ := (hi k).integrable_mul (hy k)
    have hz : (∫ u, X k u * Y k u ∂ρ) = 0 := by
      have h : ρ[X k * Y k | ℱ k] =ᵐ[ρ] 0 := by
        refine (condExp_mul_of_stronglyMeasurable_left (hx k).stronglyMeasurable hprod hY).trans ?_
        filter_upwards [hc k] with u hu
        exact mul_eq_zero_of_right _ hu
      exact (integral_condExp (ℱ.le k) (f := X k * Y k)).symm.trans
        ((integral_congr_ae h).trans (by simp))
    have step (u) : X (k+1) u = X k u + Y k u / c := by
      simp only [X,Finset.sum_range_succ,add_div,add_assoc]
    constructor
    · simp_rw [step]
      rw [integral_add ((hi k).integrable (by norm_num)) (hY.div_const _),
        integral_div,ih.1,he,zero_div,add_zero]
    · have hs (u) : X (k+1) u ^ 2 =
          X k u ^ 2 + (2 / c) * (X k u * Y k u) + Y k u ^ 2 / c ^ 2 := by
        rw [step]; ring
      have hp : Integrable (fun u => X k u * Y k u) ρ := hprod
      have hsum : Integrable (fun u => X k u ^ 2 + (2 / c) * (X k u * Y k u)) ρ :=
        (hi k).integrable_sq.add (hp.const_mul _)
      simp_rw [hs]
      rw [integral_add hsum ((hy k).integrable_sq.div_const _),
        integral_add (hi k).integrable_sq (hp.const_mul _),integral_const_mul,integral_div,
        hz,ih.2,Finset.sum_range_succ]
      ring

private theorem innovation_gap {U : Type} [m : MeasurableSpace U] (ρ : Measure U)
    [IsProbabilityMeasure ρ] {m' : MeasurableSpace U} (hm : m' ≤ m) (Y V : U → ℝ)
    (he : ρ[Y * Y | m'] =ᵐ[ρ] V) (v : ℝ) :
    |(∫ u, Y u ^ 2 ∂ρ) - v| ≤ ∫ u, |V u - v| ∂ρ := by
  have hi : Integrable V ρ := integrable_condExp.congr he
  have hv : (∫ u, Y u ^ 2 ∂ρ) = ∫ u, V u ∂ρ := by
    simp only [sq]
    exact (integral_condExp hm (f := Y * Y)).symm.trans (integral_congr_ae he)
  have h : (∫ u, V u ∂ρ) - v = ∫ u, V u - v ∂ρ := by
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [hv,h]
  exact abs_integral_le_integral_abs

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

private theorem innovation_second (hH : 0 ≤ H)
    (a : ℕ → ℕ → X → ℝ) (ha : ∀ n j, Measurable (a n j)) (ba : ∀ n j x, |a n j x| ≤ 1)
    {V : ℝ} (hv : Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      sectionVar π z n j (a n j)) / population n) atTop (𝓝 V)) :
    Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      ∫ ζ, sectionInnovation μ z F (a n j) j ζ ^ 2 ∂directLaw π μ n) / population n)
        atTop (𝓝 V) := by
  let K (n : ℕ) := NestedSampling.completed n H
  let T (n : ℕ) := (∑ j ∈ Finset.range (K n),
    ∫ ζ, sectionInnovation μ z F (a n j) j ζ ^ 2 ∂directLaw π μ n) / population n
  let U (n : ℕ) := (∑ j ∈ Finset.range (K n), sectionVar π z n j (a n j)) / population n
  have hgap : Tendsto (fun n => T n - U n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (S.bracket_array a ha ba hH)
    have hn : 0 < population n := by unfold population; positivity
    unfold T U K
    rw [Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos hn,← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun j _ => innovation_gap (directLaw π μ n)
        ((sectionFiltration X Ω n).le j) _ _
        (condExp_sectionInnovation_mul π μ S.rank S.draw (ha n j) (ba n j) n j) _)) hn.le
  change Tendsto U atTop (𝓝 V) at hv
  simpa only [sub_add_cancel,zero_add] using hgap.add hv

/-- Exact centring on every row and convergence of the actual second
moment of the projected report. The event argument reads the right
endpoint of the cell, while the conditional law uses its starting cloud. -/
theorem projection_second (hH : 0 ≤ H) {G : ℝ → X → ℝ}
    (hg : ∀ t, Measurable (G t)) (bg : ∀ t x, |G t x| ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hl : ∀ s t : ℝ, ∀ x, |G s x - G t x| ≤ C * |s-t|) :
    let P := fun n (ζ : DirectNoise X Ω n) => sectionProjection π μ z F (G 0)
      (sectionCurve G) (NestedSampling.completed n H) ζ
    (∀ n, MemLp (P n) 2 (directLaw π μ n) ∧ (∫ ζ, P n ζ ∂directLaw π μ n) = 0) ∧
      Tendsto (fun n => ∫ ζ, (P n ζ)^2 ∂directLaw π μ n) atTop
        (𝓝 (variance (G 0) π + curveVariance π z H G)) := by
  intro P
  have hinit := section_initial_second π μ (hg 0) (bg 0)
  let a := sectionCurve G
  let Y (n j : ℕ) := sectionInnovation (n := n) μ z F (a n j) j
  have ha (n j) : Measurable (a n j) := hg _
  have ba (n j x) : |a n j x| ≤ 1 := bg _ _
  have hA (n : ℕ) :
      Measurable[sectionFiltration X Ω n 0] (sectionInitial (Ω := Ω) π (G 0) n) := by
    let stat (x : Label n → X) := sqrt (population n) *
      ((∑ i, G 0 (x i)) / population n - ∫ x, G 0 x ∂π)
    have hs : Measurable stat := (((Finset.measurable_sum _ fun i _ =>
      (hg 0).comp (measurable_pi_apply i)).div_const _).sub_const _).const_mul _
    exact hs.comp (section_initial_measurable X Ω n)
  have hm (n j : ℕ) : Measurable[sectionFiltration X Ω n (j+1)] (Y n j) :=
    measurable_sectionInnovation μ S.rank S.draw (ha n j) n j
  have hi (n j : ℕ) : MemLp (Y n j) 2 (directLaw π μ n) :=
    .of_bound ((hm n j).mono ((sectionFiltration X Ω n).le _) le_rfl).aestronglyMeasurable
      (2 * 1) (ae_of_all _ (abs_sectionInnovation_le μ z F (ba n j) j))
  have hrow (n : ℕ) := projection_moments (directLaw π μ n) (sectionFiltration X Ω n)
    _ (Y n) (hA n) (hinit n).1 (hinit n).2.1 (hm n) (hi n)
    (fun j => condExp_sectionInnovation π μ S.rank S.draw (ha n j) (ba n j) n j)
    (sqrt (population n)) (NestedSampling.completed n H)
  refine ⟨fun n => ⟨(hrow n).1,(hrow n).2.1⟩,?_⟩
  have h := S.innovation_second hH a ha ba (curveVariance_sum S.rank S.uniform hg bg hC hl hH)
  refine (h.const_add (variance (G 0) π)).congr fun n => ?_
  have he := (hrow n).2.2
  rw [(hinit n).2.2,Real.sq_sqrt (by unfold population; positivity : 0 ≤ population n)] at he
  exact he.symm

end SectionRun
end ParticleReview.Growing
