module

public import ParticleScaleResponse
public import ParticleScaleKernel

/-! # Gaussian schedule on the original attempt space

Whiten the original Gaussian noise once. At time s rescale each increment
by σ exp(-s/d), leaving the independent Metropolis uniform unchanged.
The same deterministic time applies to all attempts of a birth. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d)

theorem exists_scale_whitening :
    ∃ L : Point d ≃L[ℝ] Point d, M.proposal.map L = stdGaussian (Point d) := by
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M.S)
  have hu : IsUnit B := by
    change IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toRingEquiv (CFC.sqrt M.S))
    rw [isUnit_map_iff]
    exact (CFC.isUnit_sqrt_iff _ M.S_pos.posSemidef.nonneg).mpr M.S_pos.isUnit
  obtain ⟨u,hu⟩ := hu
  let E := ContinuousLinearEquiv.unitsEquiv ℝ _ u
  have he : M.proposal = (stdGaussian (Point d)).map E := by
    change (stdGaussian (Point d)).map (fun x => 0 + B x) = _
    simp only [zero_add,← hu]
    rfl
  refine ⟨E.symm,?_⟩
  rw [he,Measure.map_map E.symm.continuous.measurable E.continuous.measurable]
  simp

def scaleIncrement (σ s : ℝ) (z : Point d) : Point d :=
  (σ * Real.exp (-s / (d : ℝ))) • (exists_scale_whitening M).choose z

theorem measurable_scaleIncrement {A : Type*} [MeasurableSpace A] (σ : ℝ)
    {s : A → ℝ} {z : A → Point d} (hs : Measurable s) (hz : Measurable z) :
    Measurable (fun a => scaleIncrement M σ (s a) (z a)) :=
  (measurable_const.mul (Real.measurable_exp.comp (hs.neg.div_const _))).smul
    ((exists_scale_whitening M).choose.continuous.measurable.comp hz)

theorem scaleIncrement_law (σ s : ℝ) :
    M.proposal.map (scaleIncrement M σ s) = scaleNormal d σ s := by
  let g := fun z : Point d => (σ * Real.exp (-s / (d : ℝ))) • z
  have hg : Measurable g := by unfold g; fun_prop
  change M.proposal.map (g ∘ (exists_scale_whitening M).choose) = _
  rw [← Measure.map_map hg (exists_scale_whitening M).choose.continuous.measurable,
    (exists_scale_whitening M).choose_spec]
  rfl

def scaleDraw (σ s : ℝ) (x : Point d) (e : Point d × ℝ) : Point d :=
  attempt M.toSamplerData 0 x (scaleIncrement M σ s e.1, e.2)

theorem measurable_scaleDraw {A : Type*} [MeasurableSpace A] (σ : ℝ)
    {s : A → ℝ} {x : A → Point d} {e : A → Point d × ℝ}
    (hs : Measurable s) (hx : Measurable x) (he : Measurable e) :
    Measurable (fun a => scaleDraw M σ (s a) (x a) (e a)) :=
  measurable_attempt M.toSamplerData measurable_const hx
    ((measurable_scaleIncrement M σ hs he.fst).prodMk he.snd)

def scaleSchedule (σ s : ℝ) : RefreshSchedule M where
  kernel _ := scaleKernel M σ s
  markov _ := inferInstance
  draw _ := scaleDraw M σ s
  measurable_draw _ := measurable_scaleDraw M σ measurable_const measurable_fst measurable_snd
  law _ x := by
    let g := Prod.map (scaleIncrement M σ s) (id : ℝ → ℝ)
    have hg : Measurable g := (measurable_scaleIncrement M σ measurable_const measurable_id).prodMap
      measurable_id
    have hi : Measurable (scaleIncrement M σ s) :=
      measurable_scaleIncrement M σ measurable_const measurable_id
    have ha : Measurable (attempt M.toSamplerData 0 x) :=
      measurable_attempt M.toSamplerData measurable_const measurable_const measurable_id
    change (M.proposal.prod unitDraw).map (attempt M.toSamplerData 0 x ∘ g) =
      ((scaleNormal d σ s).prod unitDraw).map (attempt M.toSamplerData 0 x)
    rw [← Measure.map_map ha hg]
    unfold g
    rw [← Measure.map_prod_map _ _ hi measurable_id, scaleIncrement_law, Measure.map_id]

theorem scaleSchedule_moves (σ s : ℝ) :
    (scaleSchedule M σ s).moves = List.replicate M.T (scaleKernel M σ s) :=
  List.ofFn_const M.T _

theorem scaleSchedule_reversible (σ s : ℝ) : (scaleSchedule M σ s).Reversible := by
  suffices hs : MeasurePreserving (fun z => -z) (scaleNormal d σ s) (scaleNormal d σ s) from
    fun _ => randomWalkKernel_reversible M _ hs
  refine ⟨measurable_neg,Measure.ext_of_charFun ?_⟩
  funext t
  rw [show (fun z : Point d => -z) = (fun z => (-1 : ℝ) • z) by funext z; simp,
    charFun_map_smul, neg_one_smul]
  simp only [scaleNormal,charFun_map_smul,charFun_stdGaussian,smul_neg,norm_neg]

private theorem measurable_scaleWalk_fold {A : Type*} [MeasurableSpace A] (σ : ℝ)
    {s : A → ℝ} {x : A → Point d} {e : A → Fin M.T → Point d × ℝ}
    (hs : Measurable s) (hx : Measurable x) (he : Measurable e) (l : List (Fin M.T)) :
    Measurable (fun a => l.foldl
      (fun z i => (scaleSchedule M σ (s a)).step i (r (s a)) z (e a i)) (x a)) := by
  induction l generalizing x with
  | nil => exact hx
  | cons i l ih =>
    apply ih
    have hy := measurable_scaleDraw M σ hs hx ((measurable_pi_apply i).comp he)
    have hr : Measurable (fun a => r (s a)) := Real.measurable_exp.comp hs.neg
    exact Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy) hr) hy hx

theorem scaleSchedule_measurable (σ : ℝ) : ScaleMeasurable (scaleSchedule M σ) :=
  measurable_scaleWalk_fold M σ measurable_fst measurable_snd.fst measurable_snd.snd _

end ParticleReview
