module

public import ParticleSliceStage

/-! # Reversible stages on one retained flag

A stage for flag i keeps the flag and updates the second coordinate by
its original proposal. At every other flag its proposal is the identity.
The strict test uses the rank of the pair at the same fixed cut. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Slice
variable {r : ℕ} {X : Type} [MeasurableSpace X] {π : Measure X}
    {z f : Fin r × X → ℝ} {B : ℝ}

def flagKernel (i : Fin r) (s : Stage π) : Kernel (Fin r × X) (Fin r × X) where
  toFun p := if p.1 = i then (s.K p.2).map (Prod.mk i) else Measure.dirac p
  measurable' := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((Measure.measurable_map _ measurable_prodMk_left).comp (s.K.measurable.comp measurable_snd))
    Measure.measurable_dirac

theorem flagKernel_apply (i j : Fin r) (s : Stage π) (x : X) :
    flagKernel i s (j,x) =
      if j = i then (s.K x).map (Prod.mk j) else Measure.dirac (j,x) := by
  by_cases h : j = i <;> simp [flagKernel,h]

instance flagKernel_markov (i : Fin r) (s : Stage π) : IsMarkovKernel (flagKernel i s) := by
  constructor
  rintro ⟨j,x⟩
  rw [flagKernel_apply]
  split
  · exact ⟨by rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
      preimage_univ,measure_univ]⟩
  · infer_instance

variable (ν : Measure (Fin r))

theorem flagKernel_reversible [IsProbabilityMeasure π] (i : Fin r) (s : Stage π) :
    (flagKernel i s).IsReversible (ν.prod π) := by
  intro A B hA hB
  rw [← lintegral_indicator hA,← lintegral_indicator hB,
    lintegral_prod _ (((flagKernel i s).measurable_coe hB).indicator hA).aemeasurable,
    lintegral_prod _ (((flagKernel i s).measurable_coe hA).indicator hB).aemeasurable]
  refine lintegral_congr fun j => ?_
  by_cases hj : j = i
  · have he (S T : Set (Fin r × X)) (hT : MeasurableSet T) :
        (fun x : X => S.indicator (fun p => flagKernel i s p T) (j,x)) =
          (Prod.mk j ⁻¹' S).indicator (fun x => s.K x (Prod.mk j ⁻¹' T)) := by
      funext x
      by_cases hx : (j,x) ∈ S
      · rw [indicator_of_mem hx,indicator_of_mem (by exact hx),flagKernel_apply,ite_eq_left hj,
          Measure.map_apply measurable_prodMk_left hT]
      · rw [indicator_of_notMem hx,indicator_of_notMem (by exact hx)]
    rw [he A B hB,he B A hA,lintegral_indicator (measurable_prodMk_left hA),
      lintegral_indicator (measurable_prodMk_left hB)]
    exact s.rev (measurable_prodMk_left hA) (measurable_prodMk_left hB)
  · refine lintegral_congr fun x => ?_
    by_cases ha : (j,x) ∈ A <;> by_cases hb : (j,x) ∈ B <;>
      simp [ha,hb,flagKernel_apply,hj,Measure.dirac_apply' _ hA,Measure.dirac_apply' _ hB]

variable [IsProbabilityMeasure π]

def onFlag (i : Fin r) (s : Stage π) : Stage (ν.prod π) where
  K := flagKernel i s
  markov := inferInstance
  rev := flagKernel_reversible ν i s
  prob := s.prob
  continuous := s.continuous

theorem op_onFlag (i : Fin r) (s : Stage π) (hz : Measurable z) (a : ℝ)
    (hf : Measurable f) (hb : ∀ p, |f p| ≤ B) (x : X) :
    (onFlag ν i s).op z a f (i,x) =
      s.op (fun y => z (i,y)) a (fun y => f (i,y)) x := by
  rw [Stage.op_eq _ hz a hf hb,Stage.op_eq s (z := fun y => z (i,y))
    (f := fun y => f (i,y)) (hz.comp measurable_prodMk_left) a
    (hf.comp measurable_prodMk_left) (fun _ => hb _)]
  have hg : Measurable (fun p => f (if z p < a then p else (i,x))) :=
    hf.comp (Measurable.ite (measurableSet_lt hz measurable_const) measurable_id measurable_const)
  rw [show (onFlag ν i s).K = flagKernel i s from rfl,flagKernel_apply,ite_eq_left rfl,
    integral_map measurable_prodMk_left.aemeasurable hg.aestronglyMeasurable]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  split <;> rfl

theorem op_offFlag {i j : Fin r} (hj : j ≠ i) (s : Stage π) (hz : Measurable z) (a : ℝ)
    (hf : Measurable f) (hb : ∀ p, |f p| ≤ B) (x : X) :
    (onFlag ν i s).op z a f (j,x) = f (j,x) := by
  have hg : Measurable (fun p => f (if z p < a then p else (j,x))) :=
    hf.comp (Measurable.ite (measurableSet_lt hz measurable_const) measurable_id measurable_const)
  rw [Stage.op_eq _ hz a hf hb,show (onFlag ν i s).K = flagKernel i s from rfl,
    flagKernel_apply,ite_eq_right hj,integral_dirac' _ _ hg.stronglyMeasurable,ite_self]
  ring

theorem applyList_onFlag (i : Fin r) (l : List (Stage π)) (hz : Measurable z) (a : ℝ)
    (hf : Measurable f) (hb : ∀ p, |f p| ≤ B) (x : X) :
    applyList z a (l.map (onFlag ν i)) f (i,x) =
      applyList (fun y => z (i,y)) a l (fun y => f (i,y)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    obtain ⟨hm,bm⟩ := properties hz a (l.map (onFlag ν i)) hf hb
    exact (op_onFlag ν i s hz a hm bm x).trans
      (congrArg (fun g => s.op (fun y => z (i,y)) a g x) (funext ih))

theorem applyList_offFlag {i j : Fin r} (hj : j ≠ i) (l : List (Stage π)) (hz : Measurable z)
    (a : ℝ) (hf : Measurable f) (hb : ∀ p, |f p| ≤ B) (x : X) :
    applyList z a (l.map (onFlag ν i)) f (j,x) = f (j,x) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    obtain ⟨hm,bm⟩ := properties hz a (l.map (onFlag ν i)) hf hb
    exact (op_offFlag ν hj s hz a hm bm x).trans ih

end ParticleReview.Slice
