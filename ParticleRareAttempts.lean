module

public import ConditionalBirth

/-! # Counting accepted attempts in a Gaussian birth

The count uses the primitive strict tests, including the Metropolis test.
An accepted proposal counts even when its destination equals the current
point. Rejection keeps the current point for the next attempt. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Rare
variable {d n : ℕ} (M : Model d)

/-- One exactly when the sampler takes the proposal branch of `attempt`. -/
def flag (z x : Point d) (e : Point d × ℝ) : ℝ :=
  if M.likelihood (x + e.1) > M.likelihood z ∧ M.p x > 0 ∧
    e.2 * M.p x < M.p (x + e.1) then 1 else 0

theorem measurable_flag {A : Type*} [MeasurableSpace A]
    {z x : A → Point d} {e : A → Point d × ℝ}
    (hz : Measurable z) (hx : Measurable x) (he : Measurable e) :
    Measurable fun a => flag M (z a) (x a) (e a) := by
  have hy := hx.add he.fst
  have hp : Measurable M.p := M.toSamplerData.p_measurable
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  exact Measurable.ite ((measurableSet_lt (hL.comp hz) (hL.comp hy)).inter
    ((measurableSet_lt measurable_const (hp.comp hx)).inter
    (measurableSet_lt (he.snd.mul (hp.comp hx)) (hp.comp hy)))) measurable_const measurable_const

theorem flag_mem (z x : Point d) (e : Point d × ℝ) : flag M z x e ∈ Icc (0:ℝ) 1 := by
  unfold flag
  split <;> simp

/-- The victim z stays fixed as the seed evolves through k ordered attempts. -/
def attemptCount (z : Point d) : (k : ℕ) → Point d → (Fin k → Point d × ℝ) → ℝ
  | 0, _, _ => 0
  | k+1, x, e => flag M z x (e 0) +
      attemptCount z k (attempt M.toSamplerData (M.likelihood z) x (e 0)) (fun j => e j.succ)

theorem measurable_attemptCount {A : Type*} [MeasurableSpace A] {k : ℕ}
    {z x : A → Point d} {e : A → Fin k → Point d × ℝ}
    (hz : Measurable z) (hx : Measurable x) (he : Measurable e) :
    Measurable fun a => attemptCount M (z a) k (x a) (e a) := by
  induction k generalizing x with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [attemptCount]
    have hstep := measurable_attempt M.toSamplerData
      (M.toSamplerData.likelihood_measurable.comp hz) hx ((measurable_pi_apply (0 : Fin (k+1))).comp he)
    exact (measurable_flag M hz hx he.eval).add
      (ih hstep (Measurable.of_eval (fun _ => he.eval)))

theorem attemptCount_mem (z : Point d) (k : ℕ) (x : Point d) (e : Fin k → Point d × ℝ) :
    attemptCount M z k x e ∈ Icc (0:ℝ) k := by
  induction k generalizing x with
  | zero => simp [attemptCount]
  | succ k ih =>
    rw [attemptCount, Nat.cast_succ, add_comm (k:ℝ)]
    have h := flag_mem M z x (e 0)
    exact ⟨add_nonneg h.1 (ih _ _).1, add_le_add h.2 (ih _ _).2⟩

private theorem count_dichotomy (z : Point d) (k : ℕ) (x : Point d)
    (e : Fin k → Point d × ℝ) :
    (attemptCount M z k x e = 0 ∧ (List.finRange k).foldl
      (fun y j => attempt M.toSamplerData (M.likelihood z) y (e j)) x = x) ∨
    1 ≤ attemptCount M z k x e := by
  induction k generalizing x with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ k ih =>
    rw [attemptCount, List.finRange_succ, List.foldl_cons, List.foldl_map]
    by_cases h : M.likelihood (x + (e 0).1) > M.likelihood z ∧ M.p x > 0 ∧
        (e 0).2 * M.p x < M.p (x + (e 0).1)
    · right
      rw [flag, ite_eq_left h]
      exact le_add_of_nonneg_right (attemptCount_mem M _ _ _ _).1
    have he : attempt M.toSamplerData (M.likelihood z) x (e 0) = x := ite_eq_right h
    rw [flag, ite_eq_right h, zero_add, he]
    exact ih x (fun j => e j.succ)

/-- Count over the attempts for the victim chosen by the fresh order and the
seed selected among the remaining labels. -/
def accepted (X : Label n → Point d) (e : EventNoise M.toSamplerData n) : ℝ :=
  let i := victim M.toSamplerData X e.1
  attemptCount M (X i) M.T (X (i.succAbove e.2.1)) e.2.2

theorem measurable_accepted (n : ℕ) : Measurable (Function.uncurry (accepted M (n := n))) := by
  let A := (Label n → Point d) × EventNoise M.toSamplerData n
  let i : A → Label n := fun p => victim M.toSamplerData p.1 p.2.1
  have hi : Measurable i :=
    (measurable_victim M.toSamplerData n).comp (measurable_fst.prodMk measurable_snd.fst)
  have hs : Measurable (fun p : A => (i p).succAbove p.2.2.1) :=
    (Measurable.of_discrete (f := fun p : Label n × Fin (n+1) => p.1.succAbove p.2)).comp
      (hi.prodMk measurable_snd.snd.fst)
  have select {j : A → Label n} (hj : Measurable j) : Measurable (fun p : A => p.1 (j p)) :=
    (measurable_from_prod_countable_left
      (f := fun p : (Label n → Point d) × Label n => p.1 p.2) measurable_pi_apply).comp
      (measurable_fst.prodMk hj)
  exact measurable_attemptCount M (select hi) (select hs) measurable_snd.snd.snd

variable (X : Label n → Point d) (e : EventNoise M.toSamplerData n)

theorem accepted_nonneg : 0 ≤ accepted M X e := (attemptCount_mem M _ _ _ _).1

theorem accepted_le : accepted M X e ≤ M.T := (attemptCount_mem M _ _ _ _).2

theorem accepted_one_le (h : accepted M X e ≠ 0) : 1 ≤ accepted M X e :=
  (count_dichotomy M _ _ _ _).resolve_left fun hc => h hc.1

theorem accepted_zero_copy (h : accepted M X e = 0) :
    eventBirth M.toSamplerData X e (victim M.toSamplerData X e.1) =
      X ((victim M.toSamplerData X e.1).succAbove e.2.1) := by
  let i := victim M.toSamplerData X e.1
  have hc := count_dichotomy M (X i) M.T (X (i.succAbove e.2.1)) e.2.2
  exact (hc.resolve_right (show ¬ 1 ≤ accepted M X e by rw [h]; norm_num)).2

end ParticleReview.Rare
