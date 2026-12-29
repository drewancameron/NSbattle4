module

public import ParticleTimeTravelMotionRaw
public import ParticleG4Reset
public import RefreshGaussianRows

/-! # Raw ancestral lengths on the original Gaussian row

Reset the lengths at a deterministic completed event. Each child
inherits the chosen survivor's length and adds all proposal norms.
Keep the running maximum over the live clouds, including extinct lines.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (n j : ℕ)

/-- Length of the path to a live label after k births from the reset at j. -/
def timeMotionLength : ℕ → Noise M.toSamplerData n → Label n → ℝ
  | 0, _ => fun _ => 0
  | k+1, ω =>
    let L := timeMotionLength k ω
    Function.update L (victimLabel (.gaussian M) n (j+k) ω)
      (L (parentLabel (.gaussian M) n (j+k) ω) + timeMotionRaw M (ω.2 (j+k)).2.2)

/-- Length of the path to the child born at event j+k+1. -/
def timeMotionChild (k : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  timeMotionLength M n j k ω (parentLabel (.gaussian M) n (j+k) ω) +
    timeMotionRaw M (ω.2 (j+k)).2.2

theorem timeMotionLength_succ (k : ℕ) (ω : Noise M.toSamplerData n) :
    timeMotionLength M n j (k+1) ω = Function.update (timeMotionLength M n j k ω)
      (victimLabel (.gaussian M) n (j+k) ω) (timeMotionChild M n j k ω) := by
  rw [timeMotionLength]
  rfl

/-- Maximum of all ancestral lengths observed through k births, starting at j. -/
def timeMotion : ℕ → Noise M.toSamplerData n → ℝ
  | 0, _ => 0
  | k+1, ω => max (timeMotion k ω) (timeMotionChild M n j k ω)

theorem timeMotionLength_nonneg (k : ℕ) (ω : Noise M.toSamplerData n) (b : Label n) :
    0 ≤ timeMotionLength M n j k ω b := by
  induction k generalizing b with
  | zero => exact le_rfl
  | succ k ih =>
    rw [timeMotionLength_succ,Function.update_apply]
    split
    · exact add_nonneg (ih _) (timeMotionRaw_nonneg M _)
    · exact ih _

theorem timeMotionLength_le (k : ℕ) (ω : Noise M.toSamplerData n) (b : Label n) :
    timeMotionLength M n j k ω b ≤ timeMotion M n j k ω := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [timeMotionLength_succ,Function.update_apply,timeMotion]
    split
    · exact le_max_right ..
    · exact ih.trans (le_max_left ..)

theorem timeMotion_nonneg (k : ℕ) (ω : Noise M.toSamplerData n) :
    0 ≤ timeMotion M n j k ω :=
  (timeMotionLength_nonneg M n j k ω 0).trans (timeMotionLength_le M n j k ω 0)

theorem timeMotion_mono (ω : Noise M.toSamplerData n) :
    Monotone (fun k => timeMotion M n j k ω) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [timeMotion]
  exact le_max_left ..

private theorem motion_child_measurable (k : ℕ)
    (h : Measurable[completedFiltration M.toSamplerData n (j+k)] (timeMotionLength M n j k)) :
    Measurable[completedFiltration M.toSamplerData n (j+k+1)] (timeMotionChild M n j k) := by
  have he : Measurable[completedFiltration M.toSamplerData n (j+k+1)]
      (fun ω : Noise M.toSamplerData n => ω.2 (j+k)) :=
    ((measurable_pi_apply (Fin.last (j+k))).comp measurable_snd).comp
      (comap_measurable (completedHistory M.toSamplerData n (j+k+1)))
  have hu := h.mono ((completedFiltration M.toSamplerData n).mono (Nat.le_succ _)) le_rfl
  have hv := (measurable_from_prod_countable_left (f := fun p : (Label n → ℝ) × Label n =>
    p.1 p.2) measurable_pi_apply).comp
      (hu.prodMk (measurable_parentLabel (.gaussian M) n (j+k)))
  exact hv.add ((measurable_timeMotionRaw M).comp he.snd.snd)

theorem measurable_timeMotionLength (k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n (j+k)] (timeMotionLength M n j k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hv := (measurable_victimLabel (.gaussian M) n (j+k)).mono
      (deletionSigma_le_completed_succ M.toSamplerData n (j+k)) le_rfl
    have hu := ih.mono ((completedFiltration M.toSamplerData n).mono (Nat.le_succ _)) le_rfl
    have hc := motion_child_measurable M n j k ih
    let : MeasurableSpace (Noise M.toSamplerData n) := completedFiltration M.toSamplerData n (j+k+1)
    apply Measurable.of_eval
    intro b
    simp only [timeMotionLength_succ,Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hv) hc hu.eval

theorem measurable_timeMotionChild (k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n (j+k+1)] (timeMotionChild M n j k) :=
  motion_child_measurable M n j k (measurable_timeMotionLength M n j k)

theorem measurable_timeMotion (k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n (j+k)] (timeMotion M n j k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hu := ih.mono ((completedFiltration M.toSamplerData n).mono (Nat.le_succ _)) le_rfl
    exact hu.max (measurable_timeMotionChild M n j k)

end ParticleReview.Shrinking
