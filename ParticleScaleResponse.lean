module

public import ParticleSupportedEquation

/-! # Time-dependent deterministic schedules on the strict terminal cut

Each simplex coordinate uses its own ordered list of proposals. The only
time regularity needed here is joint measurability of the simulated walk.
The pointwise bounds and strict support need no time regularity. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview

variable {d k : ℕ} {M : Model d} (S : ℝ → RefreshSchedule M)
  {f : Point d → ℝ} {s t C : ℝ}

/-- Joint measurability of the full constrained replacement as a function of
time, current position and the simulation noise for a single birth. -/
def ScaleMeasurable : Prop :=
  Measurable (fun p : ℝ × Point d × (Fin M.T → Point d × ℝ) =>
    (S p.1).walk (r p.1) p.2.1 p.2.2)

theorem scaleMeasurable_const (Q : RefreshSchedule M) :
    ScaleMeasurable (fun _ => Q) :=
  Q.measurable_walk (Real.measurable_exp.comp measurable_fst.neg)
    measurable_snd.fst measurable_snd.snd

/-- The full generators include the surface trace before support is used. -/
def scaleOrderedResponse (u : Fin k → ℝ) (f : Point d → ℝ) : Point d → ℝ :=
  (List.finRange k).foldr (fun i h => refreshBackwardGenerator M (S (u i)).moves (u i) h) f

def scaleWord (u : Fin k → ℝ) (f : Point d → ℝ) : Point d → ℝ :=
  (List.finRange k).foldr (fun i h => supportedStep (S (u i)) (u i) h) f

def scaleTerm (s t : ℝ) (f : Point d → ℝ) (k : ℕ) (x : Point d) : ℝ :=
  ∫ u in timeSimplex k s t, scaleWord S u f x

def scaleEvolution (s t : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∑' k, scaleTerm S s t f k x

def scaleResponse (s b : ℝ) : Point d → ℝ :=
  scaleEvolution S s b (cutTest M (r b) (fun _ => 1))

/-- Live variance as a function of the earlier time s, with endpoint b fixed. -/
def scaleVar (b s : ℝ) : ℝ :=
  fluidLiveMean M s (fun x => scaleResponse S s b x * scaleResponse S s b x) - 1

/-- Parent–child covariance at time s, with endpoint b fixed. -/
def scalePair (b s : ℝ) : ℝ :=
  fluidLiveMean M s (fun x => scaleResponse S s b x *
    refreshProduct M (S s).moves (r s) (scaleResponse S s b) x) - 1

theorem scaleWord_cons (v : ℝ) (u : Fin k → ℝ) (f : Point d → ℝ) :
    scaleWord S (Fin.cons v u) f = supportedStep (S v) v (scaleWord S u f) := by
  simp [scaleWord, List.finRange_succ, List.foldr_map]

@[simp] theorem scaleTerm_zero (s t : ℝ) (f : Point d → ℝ) (x : Point d) :
    scaleTerm S s t f 0 x = f x := by
  have he : timeSimplex 0 s t = univ := by ext; simp [timeSimplex,StrictMono]
  simp [scaleTerm,he,scaleWord,measureReal_def,volume_pi]

theorem abs_scaleWord_le (u : Fin k → ℝ) (hb : ∀ x, |f x| ≤ C) (x : Point d) :
    |scaleWord S u f x| ≤ C := by
  induction k generalizing x with
  | zero => exact hb x
  | succ k ih =>
    rw [← Fin.cons_self_tail u, scaleWord_cons]
    exact abs_supportedStep_le (S _) _ (ih (Fin.tail u)) x

theorem abs_scaleTerm_le (hst : s ≤ t) (hb : ∀ x, |f x| ≤ C) (k : ℕ) (x : Point d) :
    |scaleTerm S s t f k x| ≤ C * ((t-s)^k / k.factorial) := by
  have h := norm_setIntegral_le_of_norm_le_const (f := fun u => scaleWord S u f x)
    (C := C) (timeSimplex_volume_lt_top k s t) (fun u _ => abs_scaleWord_le S u hb x)
  exact h.trans (mul_le_mul_of_nonneg_left (timeSimplex_real_volume_le k hst)
    ((abs_nonneg _).trans (hb x)))

theorem abs_scaleEvolution_le (hst : s ≤ t) (hb : ∀ x, |f x| ≤ C) (x : Point d) :
    |scaleEvolution S s t f x| ≤ C * Real.exp (t-s) := by
  have hsum := (Real.summable_pow_div_factorial (t-s)).mul_left C
  apply (tsum_of_norm_bounded (f := fun k => scaleTerm S s t f k x)
    hsum.hasSum (fun k => abs_scaleTerm_le S hst hb k x)).trans_eq
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem trace_zero (M : Model d) {a : ℝ} (hz : ∀ x, a ≤ M.mass x → f x = 0) :
    tau M a f = 0 := by
  unfold tau
  have hm : MeasurableSet {x | M.mass x = a} := measurableSet_eq_fun M.measurable_mass measurable_const
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hm] with x hx
  simp [hz x (le_of_eq (show M.mass x = a from hx).symm)]

private theorem scale_cons (v : ℝ) (u : Fin k → ℝ) (f : Point d → ℝ) :
    scaleOrderedResponse S (Fin.cons v u) f =
      refreshBackwardGenerator M (S v).moves v (scaleOrderedResponse S u f) := by
  simp [scaleOrderedResponse, List.finRange_succ, List.foldr_map]

/-- Strict terminal support makes the surface term vanish at every depth. -/
theorem scale_word_supported (hs : 0 ≤ s) (hst : s ≤ t)
    (hz : ∀ x, r t ≤ M.mass x → f x = 0) {u : Fin k → ℝ} (hu : u ∈ timeSimplex k s t) :
    scaleOrderedResponse S u f = scaleWord S u f ∧
      ∀ x, r s ≤ M.mass x → scaleWord S u f x = 0 := by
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
    rw [← Fin.cons_self_tail u, scale_cons, scaleWord_cons, he]
    constructor
    · simp [refreshBackwardGenerator, hp.ne', hτ, supportedStep]
    · intro x hx
      have hle : r (u 0) ≤ M.mass x := (Real.exp_le_exp.mpr (neg_le_neg h₀.1.le)).trans hx
      simp [supportedStep, cutTest, not_lt.mpr hle]

theorem scaleEvolution_of_le (hts : t ≤ s) (f : Point d → ℝ) :
    scaleEvolution S s t f = f := by
  funext x
  rw [scaleEvolution,tsum_eq_single 0,scaleTerm_zero]
  intro k hk
  cases k with
  | zero => contradiction
  | succ k => simp [scaleTerm,timeSimplex_eq_empty_of_le k hts]

theorem scaleResponse_terminal (b : ℝ) :
    scaleResponse S b b = cutTest M (r b) (fun _ => 1) :=
  scaleEvolution_of_le S le_rfl _

theorem scaleCut_measurable (M : Model d) (b : ℝ) :
    Measurable (cutTest M (r b) (fun _ => 1)) :=
  Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    measurable_const measurable_const

theorem scaleCut_bound (M : Model d) (b : ℝ) (x : Point d) :
    |cutTest M (r b) (fun _ => 1) x| ≤ 1 := by
  unfold cutTest
  split <;> simp

theorem scaleCut_zero (M : Model d) (b : ℝ) (x : Point d) (hx : r b ≤ M.mass x) :
    cutTest M (r b) (fun _ => 1) x = 0 := ite_eq_right (not_lt.mpr hx)

theorem abs_scaleResponse_le (hst : s ≤ t) (x : Point d) :
    |scaleResponse S s t x| ≤ Real.exp (t-s) := by
  simpa only [scaleResponse,one_mul] using abs_scaleEvolution_le S hst (scaleCut_bound M t) x

theorem scaleResponse_eq_zero (hs : 0 ≤ s) (hst : s ≤ t)
    (x : Point d) (hx : r s ≤ M.mass x) : scaleResponse S s t x = 0 := by
  have he (k : ℕ) : scaleTerm S s t (cutTest M (r t) (fun _ => 1)) k x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero
      (fun u hu => (scale_word_supported S hs hst (scaleCut_zero M t) hu).2 x hx)
  simp [scaleResponse,scaleEvolution,he]

/-- The ordered series agrees with the full generator including the shell trace. -/
theorem scaleResponse_ordered (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    scaleResponse S s t x =
      ∑' k, ∫ u in timeSimplex k s t,
        scaleOrderedResponse S u (cutTest M (r t) (fun _ => 1)) x := by
  apply tsum_congr
  intro k
  apply setIntegral_congr_fun (measurableSet_timeSimplex _ _ _)
  exact fun u hu => congrFun (scale_word_supported S hs hst (scaleCut_zero M t) hu).1.symm x

/-- Each parameter may supply its own bounded measurable test and bound. -/
theorem measurable_scaleStep_family (hm : ScaleMeasurable S) {A : Type} [MeasurableSpace A]
    {u : A → ℝ} (hu : Measurable u) {F : A → Point d → ℝ}
    (hF : Measurable (Function.uncurry F)) (hb : ∀ a, ∃ B : ℝ, ∀ x, |F a x| ≤ B) :
    Measurable (fun p : A × Point d => supportedStep (S (u p.1)) (u p.1) (F p.1) p.2) := by
  let W := Fin M.T → Point d × ℝ
  let μ := Measure.pi (fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw)
  unfold ScaleMeasurable at hm
  have hp : Measurable (fun p : (A × Point d) × W => (u p.1.1,p.1.2,p.2)) :=
    (hu.comp measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hw : Measurable (fun p : (A × Point d) × W =>
      (S (u p.1.1)).walk (r (u p.1.1)) p.1.2 p.2) :=
    by simpa only [Function.comp_def] using hm.comp hp
  have hi := (hF.comp (measurable_fst.fst.prodMk hw)).stronglyMeasurable.integral_prod_right'
    (ν := μ)
  have hr : Measurable (fun y => r (u y)) := Real.measurable_exp.comp hu.neg
  refine Measurable.ite
    (measurableSet_lt (M.measurable_mass.comp measurable_snd) (hr.comp measurable_fst))
    ?_ measurable_const
  convert hi.measurable using 1
  funext p
  symm
  obtain ⟨B,hB⟩ := hb p.1
  exact (S (u p.1)).integral_walk (r (u p.1)) p.2 (F p.1) hF.of_uncurry_left hB

theorem measurable_scaleWord (hm : ScaleMeasurable S) (k : ℕ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ C) :
    Measurable (fun p : (Fin k → ℝ) × Point d => scaleWord S p.1 f p.2) := by
  let F (l : List (Fin k)) (u : Fin k → ℝ) :=
    l.foldr (fun i h => supportedStep (S (u i)) (u i) h) f
  have hF (l : List (Fin k)) :
      Measurable (Function.uncurry (F l)) ∧ ∀ u x, |F l u x| ≤ C := by
    induction l with
    | nil => exact ⟨hf.comp measurable_snd,fun _ => hb⟩
    | cons i l ih =>
      exact ⟨measurable_scaleStep_family S hm (u := fun u : Fin k → ℝ => u i) (measurable_pi_apply i) ih.1
        (fun u => ⟨C,ih.2 u⟩), fun u => abs_supportedStep_le (S (u i)) (u i) (ih.2 u)⟩
  exact (hF (List.finRange k)).1

theorem measurable_scaleTerm (hm : ScaleMeasurable S) (s t : ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ C) (k : ℕ) : Measurable (scaleTerm S s t f k) :=
  (measurable_scaleWord S hm k hf hb).stronglyMeasurable.integral_prod_left'.measurable

theorem measurable_scaleResponse (hm : ScaleMeasurable S) (b : ℝ) :
    Measurable (fun p : ℝ × Point d => scaleResponse S p.1 b p.2) := by
  apply Measurable.tsum
  intro k
  let A := ℝ × Point d
  let R := {p : A × (Fin k → ℝ) | p.2 ∈ timeSimplex k p.1.1 b}
  have hR : MeasurableSet R := by
    have he : R = (⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i < j),
        {p | p.2 i < p.2 j}) ∩ ⋂ i, {p | p.1.1 < p.2 i ∧ p.2 i < b} := by
      ext; simp [R,timeSimplex,StrictMono]
    rw [he]
    have heval (i : Fin k) : Measurable (fun p : A × (Fin k → ℝ) => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ =>
      measurableSet_lt (heval i) (heval j)).inter (.iInter fun i =>
        (measurableSet_lt measurable_fst.fst (heval i)).inter
        (measurableSet_lt (heval i) measurable_const))
  have hp : Measurable (fun p : A × (Fin k → ℝ) => (p.2,p.1.2)) :=
    measurable_snd.prodMk measurable_fst.snd
  have hw := (measurable_scaleWord S hm k (scaleCut_measurable M b) (scaleCut_bound M b)).comp hp
  have hi := (hw.indicator hR).stronglyMeasurable.integral_prod_right' (ν := volume)
  convert hi.measurable using 1
  funext p
  rw [scaleTerm,← integral_indicator (measurableSet_timeSimplex _ _ _)]
  rfl

theorem measurable_scaleStep (hm : ScaleMeasurable S) (b : ℝ) :
    Measurable (fun p : ℝ × Point d => supportedStep (S p.1) p.1 (scaleResponse S p.1 b) p.2) := by
  apply measurable_scaleStep_family S hm measurable_id
    (F := fun s => scaleResponse S s b) (measurable_scaleResponse S hm b)
  intro s
  rcases le_total s b with h | h
  · exact ⟨_,abs_scaleResponse_le S h⟩
  · rw [scaleResponse,scaleEvolution_of_le S h]
    exact ⟨1,scaleCut_bound M b⟩

end ParticleReview
