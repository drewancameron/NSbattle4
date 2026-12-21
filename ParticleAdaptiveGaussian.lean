module

public import ParticleAdaptiveRows
public import ParticleScaleSchedule
import all ConditionalBirth
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-! # Gaussian moves fitted to the actual survivors

The order fixes the victim. The covariance rule receives the other labels
in index order and counts tied positions separately. The rule cannot use
the parent draw. The resulting matrix is frozen for all T attempts.
Mathlib's centred Gaussian convention gives a zero increment off the
positive semidefinite cone. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling NestedSampling.ProofPlan
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d)

def gaussianIncrement (B : Matrix (Fin d) (Fin d) ℝ) (z : Point d) : Point d :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt B) ((exists_scale_whitening M).choose z)

private theorem measurable_matrixSqrt (d : ℕ) :
    Measurable (CFC.sqrt : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
  CFC.measurable_sqrt

theorem measurable_gaussianIncrement {A : Type*} [MeasurableSpace A]
    {B : A → Matrix (Fin d) (Fin d) ℝ} {z : A → Point d} (hB : Measurable B)
    (hz : Measurable z) : Measurable (fun a => gaussianIncrement M (B a) (z a)) := by
  have hq : Measurable (fun a => CFC.sqrt (B a)) := (measurable_matrixSqrt d).comp hB
  have hw := (exists_scale_whitening M).choose.continuous.measurable.comp hz
  have h := (Matrix.continuous_uncurry_toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).measurable.comp
    (hq.prodMk hw)
  simpa only [Function.comp_def,gaussianIncrement] using h

/-- A fixed whitening map suffices for every fitted matrix. -/
theorem gaussianIncrement_law (B : Matrix (Fin d) (Fin d) ℝ) :
    M.proposal.map (gaussianIncrement M B) = multivariateGaussian 0 B := by
  let g := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt B)
  change M.proposal.map (g ∘ (exists_scale_whitening M).choose) = _
  rw [← Measure.map_map g.continuous.measurable (exists_scale_whitening M).choose.continuous.measurable,
    (exists_scale_whitening M).choose_spec]
  simp [multivariateGaussian,g]

def gaussianDraw (B : Matrix (Fin d) (Fin d) ℝ) (x : Point d) (e : Point d × ℝ) : Point d :=
  attempt M.toSamplerData 0 x (gaussianIncrement M B e.1, e.2)

theorem measurable_gaussianDraw {A : Type*} [MeasurableSpace A]
    {B : A → Matrix (Fin d) (Fin d) ℝ} {x : A → Point d} {e : A → Point d × ℝ}
    (hB : Measurable B) (hx : Measurable x) (he : Measurable e) :
    Measurable (fun a => gaussianDraw M (B a) (x a) (e a)) :=
  measurable_attempt M.toSamplerData measurable_const hx
    ((measurable_gaussianIncrement M hB he.fst).prodMk he.snd)

def gaussianSchedule (B : Matrix (Fin d) (Fin d) ℝ) : RefreshSchedule M where
  kernel _ := randomWalkKernel M (multivariateGaussian 0 B)
  markov _ := inferInstance
  draw _ := gaussianDraw M B
  measurable_draw _ := measurable_gaussianDraw M measurable_const measurable_fst measurable_snd
  law _ x := by
    let g := Prod.map (gaussianIncrement M B) (id : ℝ → ℝ)
    have hi : Measurable (gaussianIncrement M B) :=
      measurable_gaussianIncrement M measurable_const measurable_id
    have hg : Measurable g := hi.prodMap measurable_id
    have ha : Measurable (attempt M.toSamplerData 0 x) :=
      measurable_attempt M.toSamplerData measurable_const measurable_const measurable_id
    change (M.proposal.prod unitDraw).map (attempt M.toSamplerData 0 x ∘ g) =
      ((multivariateGaussian 0 B).prod unitDraw).map (attempt M.toSamplerData 0 x)
    rw [← Measure.map_map ha hg]
    unfold g
    rw [← Measure.map_prod_map _ _ hi measurable_id,gaussianIncrement_law,Measure.map_id]

theorem gaussianSchedule_moves (B : Matrix (Fin d) (Fin d) ℝ) :
    (gaussianSchedule M B).moves =
      List.replicate M.T (randomWalkKernel M (multivariateGaussian 0 B)) :=
  List.ofFn_const M.T _

theorem gaussianSchedule_reversible (B : Matrix (Fin d) (Fin d) ℝ) :
    (gaussianSchedule M B).Reversible := by
  let Q := multivariateGaussian (0 : Point d) B
  suffices hs : MeasurePreserving (fun z => -z) Q Q from
    fun _ => randomWalkKernel_reversible M _ hs
  refine ⟨measurable_neg,Measure.ext_of_charFun ?_⟩
  funext t
  rw [show (fun z : Point d => -z) = (fun z => (-1 : ℝ) • z) by funext z; simp,
    charFun_map_smul, neg_one_smul]
  by_cases hp : B.PosSemidef
  · rw [show Q = multivariateGaussian 0 B from rfl,charFun_multivariateGaussian hp,
      charFun_multivariateGaussian hp]
    simp [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]
  · simp [Q,multivariateGaussian_of_not_posSemidef _ hp]

private theorem measurable_gaussianFold {A : Type*} [MeasurableSpace A]
    {B : A → Matrix (Fin d) (Fin d) ℝ} {q : A → ℝ} {x : A → Point d}
    {e : A → Fin M.T → Point d × ℝ}
    (hB : Measurable B) (hq : Measurable q) (hx : Measurable x)
    (he : Measurable e) (l : List (Fin M.T)) :
    Measurable (fun a => l.foldl
      (fun z i => (gaussianSchedule M (B a)).step i (q a) z (e a i)) (x a)) := by
  induction l generalizing x with
  | nil => exact hx
  | cons i l ih =>
    apply ih
    have hy := measurable_gaussianDraw M hB hx ((measurable_pi_apply i).comp he)
    exact Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy) hq) hy hx

theorem measurable_gaussianWalk {A : Type*} [MeasurableSpace A]
    {B : A → Matrix (Fin d) (Fin d) ℝ} {q : A → ℝ} {x : A → Point d}
    {e : A → Fin M.T → Point d × ℝ} (hB : Measurable B) (hq : Measurable q)
    (hx : Measurable x) (he : Measurable e) :
    Measurable (fun a => (gaussianSchedule M (B a)).walk (q a) (x a) (e a)) :=
  measurable_gaussianFold M hB hq hx he _

/-- Any Borel deterministic covariance curve meets the joint measurability
condition for the time-dependent backward response. -/
theorem gaussianSchedule_measurable {B : ℝ → Matrix (Fin d) (Fin d) ℝ} (hB : Measurable B) :
    ScaleMeasurable (fun s => gaussianSchedule M (B s)) :=
  measurable_gaussianWalk M (hB.comp measurable_fst) (Real.measurable_exp.comp measurable_fst.neg)
    measurable_snd.fst measurable_snd.snd

variable (B : (n k : ℕ) → (Fin (n+1) → Point d) → Matrix (Fin d) (Fin d) ℝ)
  (hm : ∀ n k, Measurable (B n k))

/-- A survivor-based fit counts labels even when positions coincide.
The omitted label is the actual victim for the fresh deletion order. -/
def gaussianRule : AdaptiveRule M where
  select n k X o := gaussianSchedule M (B n k (X ∘ (victim M.toSamplerData X o).succAbove))
  measurable_eventBirth n k := by
    let A := (Label n → Point d) × EventNoise M.toSamplerData n
    let i (p : A) := victim M.toSamplerData p.1 p.2.1
    have hi : Measurable i :=
      (measurable_victim M.toSamplerData n).comp (measurable_fst.prodMk measurable_snd.fst)
    have hseed : Measurable (fun p : A => (i p).succAbove p.2.2.1) :=
      (Measurable.of_discrete (f := fun p : Label n × Fin (n+1) => p.1.succAbove p.2)).comp
        (hi.prodMk measurable_snd.snd.fst)
    have hsurv : Measurable (fun p : A => p.1 ∘ (i p).succAbove) := by
      apply Measurable.of_eval
      intro j
      exact measurable_select measurable_fst
        ((Measurable.of_discrete (f := fun l : Label n => l.succAbove j)).comp hi)
    exact measurable_gaussianWalk M ((hm n k).comp hsurv)
      (M.measurable_mass.comp (measurable_select measurable_fst hi))
      (measurable_select measurable_fst hseed) measurable_snd.snd.snd

theorem gaussianRule_select (n k : ℕ) (X : Label n → Point d) (o : OrderCode n) :
    (gaussianRule M B hm).select n k X o =
      gaussianSchedule M (B n k (X ∘ (victim M.toSamplerData X o).succAbove)) := rfl

theorem gaussianRule_reversible (n k : ℕ) (X : Label n → Point d) (o : OrderCode n) :
    ((gaussianRule M B hm).select n k X o).Reversible :=
  gaussianSchedule_reversible M _

end ParticleReview
