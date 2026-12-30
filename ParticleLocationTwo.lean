module

public import ParticleLocationVariation
public import ParticleLocationKernel
public import ParticleLocationPull
public import ParticleHardBirth

/-! # Two strict location steps on the curved ridge -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open CurvedRidge

theorem square_pos : 0 < prior.real univ := by simp

def full : Family (ℝ × ℝ) prior :=
  (ellipse MeasurableSet.univ square_pos).pull id measurable_id (by simp [restricted])

theorem full_w (p : Gate.Shape) (x y : ℝ × ℝ) :
    full.w p x y = weight univ p x y := rfl

def trial (p : Gate.Shape) (w : ℝ) (x : ℝ × ℝ) :=
  Hard.strictLaw Hard.ridgeRank w x (full.kernel p x)

def twoStep (p : Gate.Shape) (w : ℝ) (x : ℝ × ℝ) :=
  (trial p w x).bind (trial p w)

private abbrev Input := Gate.Shape × ℝ × (ℝ × ℝ)

private theorem measurable_of_kernel (z : ℝ × ℝ → ℝ) (hz : Measurable z) (K : Kernel Input (ℝ × ℝ)) [IsMarkovKernel K] :
    Measurable (fun t : Input => Hard.strictLaw z t.2.1 t.2.2 (K t)) := by
  have hh : Measurable (fun u : Input × (ℝ × ℝ) =>
      if z u.2 < u.1.2.1 then u.2 else u.1.2.2) :=
    Measurable.ite (measurableSet_lt (hz.comp measurable_snd) measurable_fst.snd.fst)
      measurable_snd measurable_fst.snd.snd
  refine Measure.measurable_of_measurable_coe _ fun V hV => ?_
  have h (t : Input) : Measurable (fun y => if z y < t.2.1 then y else t.2.2) :=
    hh.comp measurable_prodMk_left
  have he (t : Input) : Hard.strictLaw z t.2.1 t.2.2 (K t) V =
      K t ((fun y => if z y < t.2.1 then y else t.2.2) ⁻¹' V) :=
    Measure.map_apply (h t) hV
  simp_rw [he]
  exact Kernel.measurable_kernel_prodMk_left (κ := K) (hh hV)

private def jointKernel (F : Family (ℝ × ℝ) prior) :
    Kernel (Gate.Shape × (ℝ × ℝ)) (ℝ × ℝ) :=
  ⟨_,F.measurable_uncurry_law⟩

private instance jointMarkov (F : Family (ℝ × ℝ) prior) : IsMarkovKernel (jointKernel F) :=
  ⟨fun t => (F.markov t.1).isProbabilityMeasure t.2⟩

theorem measurable_joint_trial :
    Measurable (fun t : Gate.Shape × ℝ × (ℝ × ℝ) => trial t.1 t.2.1 t.2.2) := by
  have h : Measurable (fun t : Input => (t.1,t.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  let K : Kernel Input (ℝ × ℝ) := (jointKernel full).comap _ h
  exact measurable_of_kernel _ (RandomRank.measurable_scoreRank prior measurable_score) K

theorem measurable_trial (p : Gate.Shape) (w : ℝ) : Measurable (trial p w) :=
  measurable_joint_trial.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

instance trial_probability (p : Gate.Shape) (w : ℝ) (x : ℝ × ℝ) :
    IsProbabilityMeasure (trial p w x) := by
  have h : Measurable (fun y => if Hard.ridgeRank y < w then y else x) :=
    Measurable.ite (measurableSet_lt (RandomRank.measurable_scoreRank prior measurable_score)
      measurable_const) measurable_id measurable_const
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr (by infer_instance)

theorem measurable_twoStep :
    Measurable (fun t : Gate.Shape × ℝ × (ℝ × ℝ) => twoStep t.1 t.2.1 t.2.2) := by
  let K : Kernel Input (ℝ × ℝ) := ⟨_,measurable_joint_trial⟩
  let : IsMarkovKernel K := ⟨fun t => trial_probability _ _ _⟩
  refine Measure.measurable_of_measurable_coe _ fun V hV => ?_
  simp only [twoStep,Measure.bind_apply hV (measurable_trial _ _).aemeasurable]
  have h : Measurable (fun z : Input × (ℝ × ℝ) => trial z.1.1 z.1.2.1 z.2 V) :=
    (Measure.measurable_coe hV).comp (measurable_joint_trial.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)))
  exact Measurable.lintegral_kernel_prod_right (κ := K)
    (f := fun t y => trial t.1 t.2.1 y V) h

end ParticleReview.Location
