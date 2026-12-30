module

public import ParticleLocationAttempt
public import ParticleHardConditional

/-! # Conditional distribution of the first birth with two location attempts

The revealed variables have the same law as in the single-attempt
walk. Conditional on them, one shape and cut govern two independent
attempts. The second attempt starts at the result of the first. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open CurvedRidge Menu

abbrev BirthInput := Hard.BirthInput

def birthInput (ζ : TargetNoise two (ℝ × ℝ) 1) : BirthInput :=
  (ζ.1,(ζ.2 0).1,(ζ.2 0).2.1)

abbrev birthInputLaw := Hard.birthInputLaw

private abbrev Attempt := Fin two.toSamplerData.T → Point 2 × ℝ

private abbrev attemptLaw : Measure Attempt :=
  Measure.pi fun _ : Fin two.toSamplerData.T => two.toSamplerData.proposal.prod unitDraw

private theorem input_prod :
    MeasurePreserving (fun ζ : TargetNoise two (ℝ × ℝ) 1 => (birthInput ζ,(ζ.2 0).2.2))
      (targetLaw two prior 1) (birthInputLaw.prod attemptLaw) := by
  let I := Measure.pi fun _ : Label 1 => prior
  let O := uniformFinite (OrderCode 1)
  let P := uniformFinite (Fin 2)
  have h := (MeasurePreserving.id I).prod
    (measurePreserving_eval_infinitePi (fun _ : ℕ => eventLaw two.toSamplerData 1) 0)
  have hg := (MeasurePreserving.id I).prod (measurePreserving_prodAssoc O P attemptLaw).symm
  exact (measurePreserving_prodAssoc I (O.prod P) attemptLaw).symm.comp (hg.comp h)

theorem birthInput_preserving :
    MeasurePreserving birthInput (targetLaw two prior 1) birthInputLaw :=
  measurePreserving_fst.comp input_prod

variable {τ : ℝ} (D : Lift two prior Hard.ridgeRank (fun p _ => full.kernel p)) [D.Joint]
    (hτ : 0 < τ)

private def birthDraw (x : BirthInput × Attempt) : ℝ × ℝ :=
  D.targetEventBirth (physicalBallFit hτ) 0 x.1.1 (x.1.2.1,x.1.2.2,x.2)

private theorem measurable_birthDraw : Measurable (birthDraw D hτ) :=
  D.measurable_targetEventBirth (physicalBallFit hτ) 0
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
    (targetLaw two prior 1).map (fun ζ => (birthInput ζ,
      D.targetBirth (physicalBallFit hτ) 1 ζ 1)) =
        birthInputLaw ⊗ₘ birthKernel D hτ := by
  let G := fun p : BirthInput × Attempt => (p.1,birthDraw D hτ p)
  have hm : Measurable G := measurable_fst.prodMk (measurable_birthDraw D hτ)
  change (targetLaw two prior 1).map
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
    targetLaw two prior 1 {ζ | (ζ.1,(ζ.2 0).1,(ζ.2 0).2.1) ∈ A ∧
      D.targetBirth (physicalBallFit hτ) 1 ζ 1 ∈ V} =
        ∫⁻ x in A, birthLaw D hτ x.1 x.2.1 x.2.2 V ∂birthInputLaw := by
  have hm := birthInput_preserving.measurable.prodMk
    (D.measurable_targetBirth (physicalBallFit hτ) 1 1)
  exact (Measure.map_apply hm (hA.prod hV)).symm.trans
    ((congrArg (fun μ => μ (A ×ˢ V)) (birth_joint_law D hτ)).trans
      (Measure.compProd_apply_prod hA hV))

/-- One full-measure set of native streams works for all destination sets. -/
theorem condDistrib_birth :
    (fun ζ => condDistrib
      (fun ξ => D.targetBirth (physicalBallFit hτ) 1 ξ 1)
      birthInput (targetLaw two prior 1) (birthInput ζ)) =ᵐ[targetLaw two prior 1]
        fun ζ => birthLaw D hτ ζ.1 (ζ.2 0).1 (ζ.2 0).2.1 := by
  have he := birth_joint_law D hτ
  rw [← birthInput_preserving.map_eq] at he
  exact ae_of_ae_map birthInput_preserving.measurable.aemeasurable
    (condDistrib_ae_eq_of_measure_eq_compProd_of_measurable birthInput_preserving.measurable
      (D.measurable_targetBirth (physicalBallFit hτ) 1 1) he)

/-- Both trials use the initial covariance and the same strict rank test. -/
theorem condDistrib_twoStep :
    (fun ζ => condDistrib
      (fun ξ => D.targetBirth (physicalBallFit hτ) 1 ξ 1)
      birthInput (targetLaw two prior 1) (birthInput ζ)) =ᵐ[targetLaw two prior 1]
        fun ζ =>
          let o := (ζ.2 0).1
          let i := (ζ.2 0).2.1
          let v := victimRank Hard.ridgeRank ζ.1 o
          twoStep ((physicalBallFit hτ).c 1 0 ζ.1 o) (Hard.ridgeRank (ζ.1 v))
            (ζ.1 (v.succAbove i)) :=
  (condDistrib_birth D hτ).trans (ae_of_all _ fun _ => birthLaw_eq D hτ _ _ _)

end ParticleReview.Location
