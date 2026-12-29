module

public import ParticleTimeTravelFamily
public import ParticleTimeTravelKernelStrip

/-! # The remaining count for one midpoint family -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n : ℕ}

def timeTravelRunning (α R ε : ℝ) (n j B : ℕ) (i : Label n) (t : ℕ) :
    Set (Noise M.toSamplerData n) :=
  timeTravelFirst M n j B ∩ (timeTravelClean M α n j (B+t) ∩
    {ω | timeMotion M n j (B+t) ω ≤ R}) ∩
  (timeTravelAlive M n (j+B) t i ∩ {ω | timeTravelMin M n ω (j+B+t) <
    timeTravelTarget M R ε n (j+B) i ω})

theorem measurable_timeTravelRunning (α R ε : ℝ) (n j B : ℕ) (i : Label n) (t : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n (j+B+t)]
      (timeTravelRunning M α R ε n j B i t) := by
  let F := completedFiltration M.toSamplerData n
  have hl := F.mono (Nat.le_add_right (j+B) t)
  have hm := measurable_timeMotion M n j (B+t)
  have hc := measurable_timeTravelClean M α n j (B+t)
  rw [← add_assoc] at hm hc
  exact ((hl _ (measurable_timeTravelFirst M n j B)).inter
    (hc.inter (measurableSet_le hm measurable_const))).inter
    ((measurable_timeTravelAlive M n (j+B) t i).inter
      (measurableSet_lt (measurable_timeTravelMin M n (j+B+t))
        ((measurable_timeTravelTarget M R ε n (j+B) i).mono hl le_rfl)))

theorem timeTravelMin_mono (ω : Noise M.toSamplerData n) :
    Monotone (timeTravelMin M n ω) := by
  intro a b hab
  exact Finset.le_inf' _ _ (fun i hi => (Finset.inf'_le
    (fun k => M.likelihood (live M.toSamplerData n ω a k)) hi).trans
    (time_travel_rising M ω i hab))

theorem timeTravelRunning_step (α R ε : ℝ) (n j B : ℕ) (i : Label n) (t : ℕ) :
    timeTravelRunning M α R ε n j B i (t+1) ⊆ timeTravelRunning M α R ε n j B i t := by
  rintro ω ⟨⟨hf,hc,hm⟩,ha,hq⟩
  obtain ⟨a,_,ha'⟩ := time_travel_survives M n (j+B) t i ha
  exact ⟨⟨hf,timeTravelClean_anti M α n j (Nat.le_succ (B+t)) hc,
    (timeMotion_mono M n j ω (Nat.le_succ (B+t))).trans hm⟩,⟨a,ha'⟩,
    (timeTravelMin_mono M ω (Nat.le_succ (j+B+t))).trans_lt hq⟩

theorem time_travel_strip_ready {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (ht : M.proposal.real {g | R ≤ ‖g‖} ≤ α/4) (j : ℕ) (ω : Noise M.toSamplerData n)
    (i : Label n) (hi : live M.toSamplerData n ω j i ∈ timeTravelH M α M.T) :
    let ε := α/(4*timeTravelPeak M)
    ε ≤ timeTravelStrip M R (live M.toSamplerData n ω j i) (timeTravelMin M n ω j) 1 := by
  have hp := timeTravelPeak_pos M
  have hs := (time_travel_cut_iff M n ω j _).mp (time_travel_mem M n ω j i)
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 3)).trans
    (time_travel_strip_lower M hi hs hR ht)

end ParticleReview.Shrinking
