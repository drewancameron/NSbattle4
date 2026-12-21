module

public import ParticleReports

/-! # Strict support of scheduled backward tests

For a terminal mark supported strictly inside its cut, each generator sees
a suffix whose physical trace is zero. The resulting evolution uses the
full ordered product at each time and the sharp factorial envelope. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview

variable {d k : ℕ} {M : Model d} (S : RefreshSchedule M)
  {f : Point d → ℝ} {s t C : ℝ}

def supportedStep (s : ℝ) (f : Point d → ℝ) : Point d → ℝ :=
  cutTest M (r s) (refreshProduct M S.moves (r s) f)

def supportedWord (u : Fin k → ℝ) (f : Point d → ℝ) : Point d → ℝ :=
  (List.finRange k).foldr (fun i h => supportedStep S (u i) h) f

def supportedTerm (s t : ℝ) (f : Point d → ℝ) (k : ℕ) (x : Point d) : ℝ :=
  ∫ u in timeSimplex k s t, supportedWord S u f x

def supportedEvolution (s t : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∑' k, supportedTerm S s t f k x

theorem measurable_supportedStep_family {A : Type*} [MeasurableSpace A]
    {u : A → ℝ} (hu : Measurable u) {F : A → Point d → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : A × Point d => supportedStep S (u p.1) (F p.1) p.2) := by
  have hr : Measurable (fun y => r (u y)) := Real.measurable_exp.comp hu.neg
  exact Measurable.ite
    (measurableSet_lt (M.measurable_mass.comp measurable_snd) (hr.comp measurable_fst))
    (measurable_refreshProduct_param M S.moves S.markov_moves hr hF) measurable_const

theorem measurable_supportedWord (k : ℕ) (hf : Measurable f) :
    Measurable (fun p : (Fin k → ℝ) × Point d => supportedWord S p.1 f p.2) := by
  let F (l : List (Fin k)) (u : Fin k → ℝ) :=
    l.foldr (fun i h => supportedStep S (u i) h) f
  have hF (l : List (Fin k)) : Measurable (Function.uncurry (F l)) := by
    induction l with
    | nil => exact hf.comp measurable_snd
    | cons i l ih => exact measurable_supportedStep_family S (measurable_pi_apply i) ih
  exact hF (List.finRange k)

theorem measurable_supportedTerm (s t : ℝ) (hf : Measurable f) (k : ℕ) :
    Measurable (supportedTerm S s t f k) :=
  (measurable_supportedWord S k hf).stronglyMeasurable.integral_prod_left'.measurable

theorem supportedWord_cons (v : ℝ) (u : Fin k → ℝ) (f : Point d → ℝ) :
    supportedWord S (Fin.cons v u) f = supportedStep S v (supportedWord S u f) := by
  simp [supportedWord, List.finRange_succ, List.foldr_map]

@[simp] theorem supportedTerm_zero (s t : ℝ) (f : Point d → ℝ) (x : Point d) :
    supportedTerm S s t f 0 x = f x := by
  have he : timeSimplex 0 s t = univ := by ext; simp [timeSimplex,StrictMono]
  simp [supportedTerm,he,supportedWord,measureReal_def,volume_pi]

theorem abs_supportedStep_le (s : ℝ) (hb : ∀ x, |f x| ≤ C) (x : Point d) :
    |supportedStep S s f x| ≤ C := by
  unfold supportedStep cutTest
  split
  · exact abs_refreshProduct_le M S.moves S.markov_moves (r s) hb x
  · simpa using (abs_nonneg _).trans (hb x)

theorem abs_supportedWord_le (u : Fin k → ℝ) (hb : ∀ x, |f x| ≤ C) (x : Point d) :
    |supportedWord S u f x| ≤ C := by
  induction k generalizing x with
  | zero => exact hb x
  | succ k ih =>
    rw [← Fin.cons_self_tail u, supportedWord_cons]
    exact abs_supportedStep_le S _ (ih (Fin.tail u)) x

theorem abs_supportedTerm_le (hst : s ≤ t) (hb : ∀ x, |f x| ≤ C) (k : ℕ) (x : Point d) :
    |supportedTerm S s t f k x| ≤ C * ((t-s)^k / k.factorial) := by
  have h := norm_setIntegral_le_of_norm_le_const (f := fun u => supportedWord S u f x)
    (C := C) (timeSimplex_volume_lt_top k s t) (fun u _ => abs_supportedWord_le S u hb x)
  exact h.trans (mul_le_mul_of_nonneg_left (timeSimplex_real_volume_le k hst)
    ((abs_nonneg _).trans (hb x)))

theorem abs_supportedEvolution_le (hst : s ≤ t) (hb : ∀ x, |f x| ≤ C) (x : Point d) :
    |supportedEvolution S s t f x| ≤ C * Real.exp (t-s) := by
  have hsum := (Real.summable_pow_div_factorial (t-s)).mul_left C
  apply (tsum_of_norm_bounded (f := fun k => supportedTerm S s t f k x)
    hsum.hasSum (fun k => abs_supportedTerm_le S hst hb k x)).trans_eq
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem trace_zero (M : Model d) {a : ℝ} (hz : ∀ x, a ≤ M.mass x → f x = 0) :
    tau M a f = 0 := by
  unfold tau
  have hm : MeasurableSet {x | M.mass x = a} := measurableSet_eq_fun M.measurable_mass measurable_const
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hm] with x hx
  simp [hz x (le_of_eq (show M.mass x = a from hx).symm)]

private theorem scheduled_cons (v : ℝ) (u : Fin k → ℝ) (f : Point d → ℝ) :
    refreshOrderedResponse M S.moves (Fin.cons v u) f =
      refreshBackwardGenerator M S.moves v (refreshOrderedResponse M S.moves u f) := by
  simp [refreshOrderedResponse, List.finRange_succ, List.foldr_map]

/-- Strict terminal support makes the surface term vanish at every depth. -/
theorem scheduled_word_supported (hs : 0 ≤ s) (hst : s ≤ t)
    (hz : ∀ x, r t ≤ M.mass x → f x = 0) {u : Fin k → ℝ} (hu : u ∈ timeSimplex k s t) :
    refreshOrderedResponse M S.moves u f = supportedWord S u f ∧
      ∀ x, r s ≤ M.mass x → supportedWord S u f x = 0 := by
  induction k generalizing s with
  | zero =>
    exact ⟨rfl, fun x hx => hz x ((Real.exp_le_exp.mpr (neg_le_neg hst)).trans hx)⟩
  | succ k ih =>
    have h₀ := hu.2 0
    have ht : Fin.tail u ∈ timeSimplex k (u 0) t := by
      refine ⟨hu.1.comp Fin.strictMono_succ, fun i => ?_⟩
      exact ⟨hu.1 (Fin.succ_pos i), (hu.2 i.succ).2⟩
    obtain ⟨he,hz'⟩ := ih (hs.trans h₀.1.le) h₀.2.le ht
    have hτ := trace_zero M hz'
    have hp := hs.trans_lt h₀.1
    rw [← Fin.cons_self_tail u, scheduled_cons, supportedWord_cons, he]
    constructor
    · simp [refreshBackwardGenerator, hp.ne', hτ, supportedStep]
    · intro x hx
      have hle : r (u 0) ≤ M.mass x := (Real.exp_le_exp.mpr (neg_le_neg h₀.1.le)).trans hx
      simp [supportedStep, cutTest, not_lt.mpr hle]

theorem backward_supported (hs : 0 ≤ s) (hst : s ≤ t)
    (hz : ∀ x, r t ≤ M.mass x → f x = 0) :
    refreshBackward M S.moves s t f = supportedEvolution S s t f := by
  funext x
  apply tsum_congr
  intro k
  cases k with
  | zero => exact (supportedTerm_zero S s t f x).symm
  | succ k =>
    apply setIntegral_congr_fun (measurableSet_timeSimplex _ _ _)
    exact fun u hu => congrFun (scheduled_word_supported S hs hst hz hu).1 x

theorem backward_eq_zero_of_mass_ge (hs : 0 ≤ s) (hst : s ≤ t)
    (hz : ∀ x, r t ≤ M.mass x → f x = 0)
    (x : Point d) (hx : r s ≤ M.mass x) : refreshBackward M S.moves s t f x = 0 := by
  rw [backward_supported S hs hst hz]
  have he (k : ℕ) : supportedTerm S s t f k x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero
      (fun u hu => (scheduled_word_supported S hs hst hz hu).2 x hx)
  simp [supportedEvolution, he]

theorem tau_backward_supported (hs : 0 ≤ s) (hst : s ≤ t)
    (hz : ∀ x, r t ≤ M.mass x → f x = 0) :
    tau M (r s) (refreshBackward M S.moves s t f) = 0 :=
  trace_zero M (backward_eq_zero_of_mass_ge S hs hst hz)

theorem abs_backward_supported_le (hs : 0 ≤ s) (hst : s ≤ t)
    (hz : ∀ x, r t ≤ M.mass x → f x = 0) (hb : ∀ x, |f x| ≤ C) (x : Point d) :
    |refreshBackward M S.moves s t f x| ≤ C * Real.exp (t-s) := by
  rw [backward_supported S hs hst hz]
  exact abs_supportedEvolution_le S hst hb x

end ParticleReview
