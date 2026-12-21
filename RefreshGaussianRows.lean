module

public import RefreshRecords
public import RefreshGaussianBalance

/-! # Pathwise recovery of the Gaussian row from the same primitives -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} (M : Model d)

/-- The original attempt at likelihood zero implements prior Metropolis.
The external strict test then imposes the actual deletion threshold. -/
def gaussian : RefreshSchedule M where
  kernel _ := metropolisKernel M.toSamplerData 0
  markov _ := inferInstance
  draw _ := attempt M.toSamplerData 0
  measurable_draw _ := measurable_attempt M.toSamplerData measurable_const measurable_fst measurable_snd
  law _ _ := rfl

theorem gaussian_reversible : (gaussian M).Reversible := fun _ => gaussianRefresh_reversible M

theorem gaussian_moves : (gaussian M).moves =
    List.replicate M.T (metropolisKernel M.toSamplerData 0) :=
  List.ofFn_const M.T _

/-- Even a rejected unrestricted move returns the original position when
its seed lies exactly on the deleted shell. -/
theorem gaussian_step (i : Fin M.T) (z x : Point d) (e : Point d × ℝ) :
    (gaussian M).step i (M.mass z) x e = attempt M.toSamplerData (M.likelihood z) x e := by
  have hp : 0 < M.likelihood (x + e.1) := Real.exp_pos _
  change (if M.mass (attempt M.toSamplerData 0 x e) < M.mass z then
    attempt M.toSamplerData 0 x e else x) = _
  have hl : M.toSamplerData.likelihood = M.likelihood := rfl
  simp only [attempt, hl, hp, true_and, gt_iff_lt, M.likelihood_lt_iff_mass_lt]
  split_ifs <;> first | rfl | tauto

theorem gaussian_walk (z x : Point d) (steps : Fin M.T → Point d × ℝ) :
    (gaussian M).walk (M.mass z) x steps =
      (List.finRange M.T).foldl (fun y i => attempt M.toSamplerData (M.likelihood z) y (steps i)) x := by
  simp only [walk, gaussian_step]

theorem gaussian_eventBirth {n : ℕ} (X : Label n → Point d)
    (e : EventNoise M.toSamplerData n) (i : Label n) :
    (gaussian M).eventBirth X e i = NestedSampling.eventBirth M.toSamplerData X e i :=
  gaussian_walk M _ _ _

theorem gaussian_live (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (gaussian M).live n ω k = NestedSampling.live M.toSamplerData n ω k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [live, NestedSampling.live, ih, gaussian_eventBirth]

theorem gaussian_birth (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    (gaussian M).birth n ω j = NestedSampling.birth M.toSamplerData n ω j := by
  simp only [birth, NestedSampling.birth, gaussian_live, gaussian_eventBirth]

theorem gaussian_deleted (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    (gaussian M).deleted n ω j = NestedSampling.deleted M.toSamplerData n ω j := by
  simp only [deleted, NestedSampling.deleted, gaussian_live]

theorem gaussian_liveMean (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ) :
    (gaussian M).liveMean n ω k f = NestedSampling.liveMean M.toSamplerData n ω k f := by
  simp only [liveMean, NestedSampling.liveMean, gaussian_live]

theorem gaussian_recordMean (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ) :
    (gaussian M).recordMean n ω k f = NestedSampling.recordMean M n ω k f := by
  simp only [recordMean, NestedSampling.recordMean, gaussian_liveMean, gaussian_birth]

theorem gaussian_recordAt (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f : Point d → ℝ) :
    (gaussian M).recordAt n ω t f = NestedSampling.recordAt M n ω t f := by
  simp only [recordAt, NestedSampling.recordAt, gaussian_recordMean, gaussian_birth]

theorem gaussian_currentMass (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (gaussian M).currentMass n ω k = NestedSampling.currentMass M n ω k := by
  simp only [currentMass, NestedSampling.currentMass, gaussian_live]

theorem gaussian_revealedMass (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (gaussian M).revealedMass n ω k = NestedSampling.revealedMass M n ω k := by
  simp only [revealedMass, NestedSampling.revealedMass, gaussian_deleted]

end NestedSampling.RefreshSchedule
