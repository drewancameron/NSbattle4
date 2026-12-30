module

public import ParticleSectionJointCurve
public import ParticleSectionJointSum
public import ParticleSectionJointRegular
public import ParticleSectionJointVariance

/-! # The covariance matrix for a common section horizon

A finite family of marks determines one matrix. Every quadratic form
is the scalar response variance for the corresponding linear combination,
so the matrix is positive semidefinite even for repeated marks. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {H δ : ℝ} {p : ℕ}
    {f : Fin p → X → ℝ}

def sectionResponseCov (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z f g : X → ℝ) (H : ℝ) :=
  sectionCurveCov π z H (sectionBackwardCurve D Q z f H) (sectionBackwardCurve D Q z g H)

def sectionResponseMatrix (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z : X → ℝ) (f : Fin p → X → ℝ) (H : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j => sectionResponseCov π D Q z (f i) (f j) H

theorem sectionResponseCov_self (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] {g : X → ℝ}
    (hz : Measurable z) (hH : 0 ≤ H) (hg : Measurable g) (bg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    sectionResponseCov π D Q z g g H = sectionResponseVariance π D Q z g H :=
  sectionCurveCov_self π z H _ ((sectionBackwardCurve_regular D Q hz hH hg bg).1 0)

theorem sectionResponseVariance_sum (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (hz : Measurable z) (hu : π.map z = unitDraw)
    (hH : 0 ≤ H) (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C)
    (a : Fin p → ℝ) :
    sectionResponseVariance π D Q z (fun x => ∑ i, a i * f i x) H =
      ∑ i, ∑ j, a i * a j * sectionResponseMatrix π D Q z f H i j := by
  let G i := sectionBackwardCurve D Q z (f i) H
  have reg i := sectionBackwardCurve_regular D Q hz hH (hf i) (bf i)
  have eq (s : ℝ) (hs : s ∈ Icc 0 H) :
      sectionBackwardCurve D Q z (fun x => ∑ i, a i * f i x) H s =
        (fun x => ∑ i, a i * G i s x) :=
    funext (sectionBackwardCurve_sum D Q hz hH hf bf a hs)
  refine Eq.trans ?_ (sectionCurveCov_sum hz hu hH G (fun i => (reg i).1)
    (fun i => (reg i).2.1) (fun i => (reg i).2.2) a)
  rw [sectionResponseVariance,eq 0 ⟨le_rfl,hH⟩]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hH] at hs
  exact congrArg (fun g => sectionVarAt π z g s) (eq s hs)

theorem SectionRun.response_psd (S : SectionRun π μ ν D Q z F) (hH : 0 ≤ H)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) :
    (sectionResponseMatrix π D Q z f H).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    exact sectionCurveCov_comm π z H (sectionBackwardCurve D Q z (f j) H)
      (sectionBackwardCurve D Q z (f i) H)
  intro a
  obtain ⟨hm,hb⟩ := sectionMark_sum hf bf a
  have h := S.response_variance_nonneg hH hm hb
  rw [sectionResponseVariance_sum D Q S.rank S.uniform hH hf bf a] at h
  refine h.trans_eq ?_
  simp only [star_trivial,dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end ParticleReview.Growing
