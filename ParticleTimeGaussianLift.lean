module

public import ParticleTimeClosureDefs
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-! # Weak limits of scaled fitted laws

The fitted law `meshFitLaw M (log u, v, w)` is the image of an independent
rank draw and a standard normal draw under an affine shape. If a rescaled
shape is `a n * X n y + b n + c n * z` with a weakly convergent transform
`X n` of the rank draw and convergent coefficients, then the rescaled fitted
laws converge weakly to the corresponding affine image of the product of
the rank limit and the standard normal law. The limiting Gaussian
coefficient may vanish. -/

@[expose] public section
noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ}

/-- The fitted law at mass `u` as an explicit image of the product of the
rank law and the standard normal law. -/
theorem meshFitLaw_log (M : Model d) (u : Set.Ioi (0:ℝ)) (v w : ℝ) :
    (meshFitLaw M (Real.log u.val, v, w) : Measure ℝ) =
      ((rankLaw M u).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ =>
        Real.exp v * (q.1 - u.val ^ peakExponent M / (peakExponent M + 1)) + w * q.2) := by
  have key : ∀ u' : Set.Ioi (0:ℝ), u' = u →
      ((meshRankLaw M u'.property (peakExponent_pos M) : Measure ℝ).prod (gaussianReal 0 1)).map
        (timeFitShape (peakExponent M) (Real.log u.val, v, w)) =
      ((rankLaw M u).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ =>
        Real.exp v * (q.1 - u.val ^ peakExponent M / (peakExponent M + 1)) + w * q.2) := by
    intro u' hu
    subst hu
    have hf : timeFitShape (peakExponent M) (Real.log u'.val, v, w) = fun q : ℝ × ℝ =>
        Real.exp v * (q.1 - u'.val ^ peakExponent M / (peakExponent M + 1)) + w * q.2 := by
      funext q
      simp only [timeFitShape, Real.exp_log u'.property]
    rw [hf]
    rfl
  exact key ⟨Real.exp (Real.log u.val), Real.exp_pos _⟩ (Subtype.ext (Real.exp_log u.property))

/-- Weak limit of scaled fitted laws with varying affine coefficients. -/
theorem gaussian_lift (M : Model d) (u : ℕ → Set.Ioi (0:ℝ)) (v w s : ℕ → ℝ) (X : ℕ → ℝ → ℝ)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (a b c : ℕ → ℝ) (A B C : ℝ)
    (hx : TendstoInDistribution X atTop id (fun n => rankLaw M (u n)) Q)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (hc : Tendsto c atTop (𝓝 C))
    (he : ∀ n y z, s n * (Real.exp (v n) * (y - (u n).val ^ peakExponent M /
      (peakExponent M + 1)) + w n * z) = a n * X n y + b n + c n * z) :
    TendstoInDistribution (fun n (y : ℝ) => s n * y) atTop (fun z => A * z.1 + B + C * z.2)
      (fun n => (meshFitLaw M (Real.log (u n).val, v n, w n) : Measure ℝ))
      (Q.prod (gaussianReal 0 1)) := by
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  let Qp : ProbabilityMeasure ℝ := ⟨Q, inferInstance⟩
  let μ : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨(rankLaw M (u n)).map (X n), inferInstance⟩
  have hμ : Tendsto μ atTop (𝓝 Qp) := by
    have h := hx.tendsto
    have e : ∀ h' : IsProbabilityMeasure (Q.map id),
        (⟨Q.map id, h'⟩ : ProbabilityMeasure ℝ) = Qp := fun _ => Subtype.ext Measure.map_id
    rw [e] at h
    exact h
  let θ : ℕ → ℝ × ℝ × ℝ := fun n => (a n, b n, c n)
  have hθ : Tendsto θ atTop (𝓝 (A, B, C)) := ha.prodMk_nhds (hb.prodMk_nhds hc)
  let G : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q => q.1.1 * q.2.1 + q.1.2.1 + q.1.2.2 * q.2.2
  have hG : Continuous G := by fun_prop
  have h1 : Tendsto (fun n => (μ n).prod γ) atTop (𝓝 (Qp.prod γ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (Qp, γ)).comp
      (hμ.prodMk_nhds tendsto_const_nhds)
  have h2 : Tendsto (fun n => (diracProba (θ n)).prod ((μ n).prod γ)) atTop
      (𝓝 ((diracProba (A, B, C)).prod (Qp.prod γ))) :=
    (ProbabilityMeasure.continuous_prod.tendsto (diracProba (A, B, C), Qp.prod γ)).comp
      (((continuous_diracProba.tendsto (A, B, C)).comp hθ).prodMk_nhds h1)
  have h3 : Tendsto (fun n => ((diracProba (θ n)).prod ((μ n).prod γ)).map G)
      atTop (𝓝 (((diracProba (A, B, C)).prod (Qp.prod γ)).map G)) :=
    ((ProbabilityMeasure.continuous_map hG).tendsto _).comp h2
  have hslice : ∀ (z : ℝ × ℝ × ℝ) (ν : Measure (ℝ × ℝ)) [SFinite ν],
      ((Measure.dirac z).prod ν).map G = ν.map (fun q : ℝ × ℝ => G (z, q)) := by
    intro z ν _
    rw [Measure.dirac_prod, Measure.map_map hG.measurable measurable_prodMk_left]
    rfl
  have hscale (n : ℕ) : Measurable fun y : ℝ => s n * y := measurable_const.mul measurable_id
  have hlimit : Measurable fun z : ℝ × ℝ => A * z.1 + B + C * z.2 := by fun_prop
  refine ⟨fun n => (hscale n).aemeasurable, hlimit.aemeasurable, ?_⟩
  have hend : (((diracProba (A, B, C)).prod (Qp.prod γ)).map G :
      ProbabilityMeasure ℝ) = ⟨(Q.prod (gaussianReal 0 1)).map
        (fun z : ℝ × ℝ => A * z.1 + B + C * z.2),
        inferInstance⟩ := by
    apply Subtype.ext
    exact hslice (A, B, C) (Q.prod (gaussianReal 0 1))
  rw [hend] at h3
  refine h3.congr fun n => ?_
  apply Subtype.ext
  change ((Measure.dirac (θ n)).prod
      (((rankLaw M (u n)).map (X n)).prod (gaussianReal 0 1))).map G =
    (meshFitLaw M (Real.log (u n).val, v n, w n) : Measure ℝ).map (fun y : ℝ => s n * y)
  have hX := hx.forall_aemeasurable n
  have hpair : AEMeasurable (Prod.map (X n) (id : ℝ → ℝ))
      ((rankLaw M (u n)).prod (gaussianReal 0 1)) :=
    (hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable
  have hprod : ((rankLaw M (u n)).map (X n)).prod (gaussianReal 0 1) =
      ((rankLaw M (u n)).prod (gaussianReal 0 1)).map (Prod.map (X n) id) := by
    have h := Measure.map_prod_map_of_aemeasurable (rankLaw M (u n)) (gaussianReal 0 1) hX
      (aemeasurable_id (μ := gaussianReal 0 1))
    rwa [Measure.map_id] at h
  have hθm : Measurable fun q : ℝ × ℝ => G (θ n, q) := hG.measurable.comp measurable_prodMk_left
  have hshape : Measurable fun q : ℝ × ℝ =>
      Real.exp (v n) * (q.1 - (u n).val ^ peakExponent M / (peakExponent M + 1)) + w n * q.2 := by
    fun_prop
  rw [hslice, hprod, AEMeasurable.map_map_of_aemeasurable hθm.aemeasurable hpair,
    meshFitLaw_log, Measure.map_map (hscale n) hshape]
  congr 1
  funext q
  exact (he n q.1 q.2).symm

end ParticleReview.Shrinking.TimeClosure
