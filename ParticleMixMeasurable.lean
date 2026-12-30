module

public import ParticleMenuNative

/-! # Measurable births for a measurable family of schedules

The index of the schedule may vary with the sample point. Joint
measurability of each attempted draw in the index, current state and proposal
block replaces the countable case analysis used for a finite menu. For target
presentations the rank is one fixed measurable function, so the strict
likelihood test does not depend on the index. Rejection keeps the current
state and consumes its attempt. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Mix

variable {d n : ℕ} {M : Model d} {ι : Type} [MeasurableSpace ι]
  {Ω : Type*} [MeasurableSpace Ω]

/-- Evaluate a measurable cloud at a measurable label. -/
theorem measurable_select {F : Type*} [MeasurableSpace F]
    {X : Ω → Label n → F} (hX : Measurable X) {i : Ω → Label n} (hi : Measurable i) :
    Measurable (fun w => X w (i w)) :=
  (measurable_from_prod_countable_left (f := fun p : (Label n → F) × Label n => p.1 p.2)
    measurable_pi_apply).comp (hX.prodMk hi)

/-- The seed of the replacement among the survivors of label `v`. -/
theorem measurable_seed {b : Ω → EventNoise M.toSamplerData n} {v : Ω → Label n}
    (hb : Measurable b) (hv : Measurable v) :
    Measurable (fun w => (v w).succAbove (b w).2.1) :=
  (Measurable.of_discrete (f := fun q : Label n × Fin (n+1) => q.1.succAbove q.2)).comp
    (hv.prodMk hb.snd.fst)

section Schedule
variable (S : ι → RefreshSchedule M) {p : Ω → ι}

/-- One strict attempt of the schedule selected at the sample point. -/
theorem measurable_step
    (hS : ∀ j, Measurable (fun q : ι × Point d × Point d × ℝ => (S q.1).draw j q.2.1 q.2.2))
    (j : Fin M.T) {a : Ω → ℝ} {x : Ω → Point d} {e : Ω → Point d × ℝ}
    (hp : Measurable p) (ha : Measurable a) (hx : Measurable x) (he : Measurable e) :
    Measurable (fun w => (S (p w)).step j (a w) (x w) (e w)) := by
  have hy : Measurable (fun w => (S (p w)).draw j (x w) (e w)) :=
    (hS j).comp (hp.prodMk (hx.prodMk he))
  exact Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy) ha) hy hx

/-- All attempts in order, each from the current position. -/
theorem measurable_walk
    (hS : ∀ j, Measurable (fun q : ι × Point d × Point d × ℝ => (S q.1).draw j q.2.1 q.2.2))
    {a : Ω → ℝ} {x : Ω → Point d} {e : Ω → Fin M.T → Point d × ℝ}
    (hp : Measurable p) (ha : Measurable a) (hx : Measurable x) (he : Measurable e) :
    Measurable (fun w => (S (p w)).walk (a w) (x w) (e w)) := by
  unfold RefreshSchedule.walk
  induction List.finRange M.T generalizing x with
  | nil => exact hx
  | cons j js ih => exact ih (measurable_step S hS j hp ha hx he.eval)

/-- The replacement for label `v` under the schedule selected at the sample
point. The selection, cloud, event block and label are arbitrary measurable
maps on a common space. -/
theorem measurable_birth
    (hS : ∀ j, Measurable (fun q : ι × Point d × Point d × ℝ => (S q.1).draw j q.2.1 q.2.2))
    {X : Ω → Label n → Point d} {b : Ω → EventNoise M.toSamplerData n} {v : Ω → Label n}
    (hp : Measurable p) (hX : Measurable X) (hb : Measurable b) (hv : Measurable v) :
    Measurable (fun w => (S (p w)).eventBirth (X w) (b w) (v w)) :=
  measurable_walk S hS hp (M.measurable_mass.comp (measurable_select hX hv))
    (measurable_select hX (measurable_seed hb hv)) hb.snd.snd

end Schedule

section Target
variable {E : Type*} [MeasurableSpace E] {S : ι → RefreshSchedule M}
  (P : ∀ i, Conull.Presentation (S i) E) {z : E → ℝ} {p : Ω → ι}

omit [MeasurableSpace ι] in
/-- With a common rank the target likelihood is the same function for every
index. -/
theorem likelihood_eq (hr : ∀ i, (P i).rank = z) (i : ι) (x : E) :
    (P i).likelihood x = 1 - z x := by
  rw [Conull.Presentation.likelihood, hr i]

omit [MeasurableSpace ι] in
theorem measurable_likelihood (hz : Measurable z) (hr : ∀ i, (P i).rank = z)
    {x : Ω → E} (hx : Measurable x) :
    Measurable (fun w => (P (p w)).likelihood (x w)) := by
  have h : (fun w => (P (p w)).likelihood (x w)) = fun w => 1 - z (x w) :=
    funext fun w => likelihood_eq P hr (p w) (x w)
  rw [h]
  exact measurable_const.sub (hz.comp hx)

/-- One strict target attempt of the presentation selected at the sample point. -/
theorem measurable_targetStep (hz : Measurable z) (hr : ∀ i, (P i).rank = z)
    (hP : ∀ j, Measurable (fun q : ι × E × Point d × ℝ => (P q.1).draw j q.2.1 q.2.2))
    (j : Fin M.T) {level : Ω → ℝ} {x : Ω → E} {e : Ω → Point d × ℝ}
    (hp : Measurable p) (hl : Measurable level) (hx : Measurable x) (he : Measurable e) :
    Measurable (fun w => (P (p w)).step j (level w) (x w) (e w)) := by
  have hy : Measurable (fun w => (P (p w)).draw j (x w) (e w)) :=
    (hP j).comp (hp.prodMk (hx.prodMk he))
  exact Measurable.ite (measurableSet_lt hl (measurable_likelihood P hz hr hy)) hy hx

theorem measurable_targetWalk (hz : Measurable z) (hr : ∀ i, (P i).rank = z)
    (hP : ∀ j, Measurable (fun q : ι × E × Point d × ℝ => (P q.1).draw j q.2.1 q.2.2))
    {level : Ω → ℝ} {x : Ω → E} {e : Ω → Fin M.T → Point d × ℝ}
    (hp : Measurable p) (hl : Measurable level) (hx : Measurable x) (he : Measurable e) :
    Measurable (fun w => (P (p w)).walk (level w) (x w) (e w)) := by
  unfold Conull.Presentation.walk
  induction List.finRange M.T generalizing x with
  | nil => exact hx
  | cons j js ih => exact ih (measurable_targetStep P hz hr hP j hp hl hx he.eval)

/-- The target replacement for label `v` under the presentation selected at
the sample point. Only the attempted draws depend on the index. -/
theorem measurable_targetBirth (hz : Measurable z) (hr : ∀ i, (P i).rank = z)
    (hP : ∀ j, Measurable (fun q : ι × E × Point d × ℝ => (P q.1).draw j q.2.1 q.2.2))
    {X : Ω → Label n → E} {b : Ω → EventNoise M.toSamplerData n} {v : Ω → Label n}
    (hp : Measurable p) (hX : Measurable X) (hb : Measurable b) (hv : Measurable v) :
    Measurable (fun w => (P (p w)).eventBirth (X w) (b w) (v w)) :=
  measurable_targetWalk P hz hr hP hp
    (measurable_likelihood P hz hr (measurable_select hX hv))
    (measurable_select hX (measurable_seed hb hv)) hb.snd.snd

end Target

end ParticleReview.Mix
