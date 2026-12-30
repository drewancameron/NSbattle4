module

public import ParticleHardBirth

/-! # The conditional distribution of the first native birth

For three labels and one attempt, reveal the cloud, order and parent
index. The remaining attempt block is independent. The conditional
kernel below integrates that block, including both rejection tests. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Hard
open CurvedRidge Menu

abbrev BirthInput := (Label 1 → ℝ × ℝ) × OrderCode 1 × Fin 2

def birthInput (ζ : TargetNoise one (ℝ × ℝ) 1) : BirthInput :=
  (ζ.1,(ζ.2 0).1,(ζ.2 0).2.1)

def birthInputLaw : Measure BirthInput :=
  (Measure.pi fun _ : Label 1 => prior).prod
    ((uniformFinite (OrderCode 1)).prod (uniformFinite (Fin 2)))

instance : IsProbabilityMeasure birthInputLaw := by unfold birthInputLaw; infer_instance

private abbrev Attempt := Fin one.toSamplerData.T → Point 2 × ℝ

private abbrev attemptLaw : Measure Attempt :=
  Measure.pi fun _ : Fin one.toSamplerData.T => one.toSamplerData.proposal.prod unitDraw

private theorem input_prod :
    MeasurePreserving (fun ζ : TargetNoise one (ℝ × ℝ) 1 => (birthInput ζ,(ζ.2 0).2.2))
      (targetLaw one prior 1) (birthInputLaw.prod attemptLaw) := by
  let I := Measure.pi fun _ : Label 1 => prior
  let O := uniformFinite (OrderCode 1)
  let P := uniformFinite (Fin 2)
  have h := (MeasurePreserving.id I).prod
    (measurePreserving_eval_infinitePi (fun _ : ℕ => eventLaw one.toSamplerData 1) 0)
  have hg := (MeasurePreserving.id I).prod (measurePreserving_prodAssoc O P attemptLaw).symm
  exact (measurePreserving_prodAssoc I (O.prod P) attemptLaw).symm.comp (hg.comp h)

theorem birthInput_preserving :
    MeasurePreserving birthInput (targetLaw one prior 1) birthInputLaw :=
  measurePreserving_fst.comp input_prod

variable {τ : ℝ} (D : Lift one prior ridgeRank (Gate.base zero_lt_one (ballBase 1)))
    (hτ : 0 < τ)

private def birthDraw (x : BirthInput × Attempt) : ℝ × ℝ :=
  (D.screened ellipsoid).targetEventBirth (physicalBallFit hτ) 0 x.1.1 (x.1.2.1,x.1.2.2,x.2)

private theorem measurable_birthDraw : Measurable (birthDraw D hτ) :=
  (D.screened ellipsoid).measurable_targetEventBirth (physicalBallFit hτ) 0
    measurable_fst.fst (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd))

private theorem measurable_attempt (x : BirthInput) :
    Measurable (fun e => birthDraw D hτ (x,e)) :=
  (measurable_birthDraw D hτ).comp measurable_prodMk_left

theorem measurable_birthLaw {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) :
    Measurable (fun x : BirthInput => birthLaw D hτ x.1 x.2.1 x.2.2 V) := by
  change Measurable (fun x : BirthInput => (attemptLaw.map (fun e => birthDraw D hτ (x,e))) V)
  simp_rw [Measure.map_apply (measurable_attempt D hτ _) hV]
  exact measurable_measure_prodMk_left (ν := attemptLaw) (measurable_birthDraw D hτ hV)

def birthKernel : Kernel BirthInput (ℝ × ℝ) where
  toFun x := birthLaw D hτ x.1 x.2.1 x.2.2
  measurable' := Measure.measurable_of_measurable_coe _ fun _ => measurable_birthLaw D hτ

instance : IsMarkovKernel (birthKernel D hτ) := by
  refine ⟨fun x => ⟨?_⟩⟩
  change (attemptLaw.map (fun e => birthDraw D hτ (x,e))) univ = 1
  rw [Measure.map_apply (measurable_attempt D hτ x) MeasurableSet.univ,preimage_univ,measure_univ]

/-- The full joint law of the revealed variables and the actual first birth. -/
theorem birth_joint_law :
    (targetLaw one prior 1).map (fun ζ => (birthInput ζ,
      (D.screened ellipsoid).targetBirth (physicalBallFit hτ) 1 ζ 1)) =
        birthInputLaw ⊗ₘ birthKernel D hτ := by
  let G := fun p : BirthInput × Attempt => (p.1,birthDraw D hτ p)
  have hm : Measurable G := measurable_fst.prodMk (measurable_birthDraw D hτ)
  change (targetLaw one prior 1).map
    (G ∘ fun ζ => (birthInput ζ,(ζ.2 0).2.2)) = _
  rw [← Measure.map_map hm input_prod.measurable,input_prod.map_eq]
  ext E hE
  rw [Measure.map_apply hm hE,Measure.prod_apply (hm hE),Measure.compProd_apply hE]
  apply lintegral_congr
  intro x
  change _ = (attemptLaw.map (fun e => birthDraw D hτ (x,e))) (Prod.mk x ⁻¹' E)
  rw [Measure.map_apply (measurable_attempt D hτ x) (measurable_prodMk_left hE)]
  rfl

/-- The integral identity holds for every measurable input event and
every measurable destination set. -/
theorem birthLaw_conditional {A : Set BirthInput} {V : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) (hV : MeasurableSet V) :
    targetLaw one prior 1 {ζ | (ζ.1,(ζ.2 0).1,(ζ.2 0).2.1) ∈ A ∧
      (D.screened ellipsoid).targetBirth (physicalBallFit hτ) 1 ζ 1 ∈ V} =
        ∫⁻ x in A, birthLaw D hτ x.1 x.2.1 x.2.2 V ∂birthInputLaw := by
  have hm := birthInput_preserving.measurable.prodMk
    ((D.screened ellipsoid).measurable_targetBirth (physicalBallFit hτ) 1 1)
  exact (Measure.map_apply hm (hA.prod hV)).symm.trans
    ((congrArg (fun μ => μ (A ×ˢ V)) (birth_joint_law D hτ)).trans
      (Measure.compProd_apply_prod hA hV))

/-- One full-measure set of native streams works for all destination sets. -/
theorem condDistrib_birth :
    (fun ζ => condDistrib
      (fun ξ => (D.screened ellipsoid).targetBirth (physicalBallFit hτ) 1 ξ 1)
      birthInput (targetLaw one prior 1) (birthInput ζ)) =ᵐ[targetLaw one prior 1]
        fun ζ => birthLaw D hτ ζ.1 (ζ.2 0).1 (ζ.2 0).2.1 := by
  have he := birth_joint_law D hτ
  rw [← birthInput_preserving.map_eq] at he
  exact ae_of_ae_map birthInput_preserving.measurable.aemeasurable
    (condDistrib_ae_eq_of_measure_eq_compProd_of_measurable birthInput_preserving.measurable
      ((D.screened ellipsoid).measurable_targetBirth (physicalBallFit hτ) 1 1) he)

end ParticleReview.Hard
