module

public import PopulationBalance
public import MassGeometry
public import ProofPlan

/-! # Pathwise mass cutoffs and trimming of historical records -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace NestedSampling
variable {d : ℕ}

/-- Every accepted attempt exceeds the deletion likelihood. Rejection preserves any seed
whose likelihood already lies at or above that threshold, including a tied survivor. -/
private theorem le_likelihood_walk (D : SamplerData d) (level : ℝ)
    (steps : Fin D.T → Point d × ℝ) (js : List (Fin D.T)) (x : Point d)
    (hx : level ≤ D.likelihood x) :
    level ≤ D.likelihood (js.foldl (fun z j => attempt D level z (steps j)) x) := by
  induction js generalizing x with
  | nil => exact hx
  | cons j js ih =>
    apply ih
    dsimp only [attempt]
    split
    · rename_i haccept
      exact haccept.1.le
    · exact hx

/-- The newborn at event k+1 meets the likelihood threshold of that event's deletion. -/
theorem likelihood_deleted_le_birth (D : SamplerData d) (n : ℕ) (ω : Noise D n) (k : ℕ) :
    D.likelihood (deleted D n ω (k+1)) ≤ D.likelihood (birth D n ω (k+1)) := by
  apply le_likelihood_walk
  exact ProofPlan.victim_min D _ _ _

/-- In mass coordinates the newborn may tie the deleted record but cannot exceed it. -/
theorem mass_birth_le_deleted (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    M.mass (birth M.toSamplerData n ω (k+1)) ≤ M.mass (deleted M.toSamplerData n ω (k+1)) :=
  le_of_not_gt fun h => (likelihood_deleted_le_birth M.toSamplerData n ω k).not_gt
    ((M.likelihood_lt_iff_mass_lt _ _).mpr h)

theorem mass_live_le_currentMass (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (i : Label n) :
    M.mass (live M.toSamplerData n ω k i) ≤ currentMass M n ω k :=
  Finset.le_sup' (fun j => M.mass (live M.toSamplerData n ω k j)) (Finset.mem_univ i)

private theorem mass_deleted_succ (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    M.mass (deleted M.toSamplerData n ω (k+1)) = currentMass M n ω k :=
  ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt n ω k

/-- The maximum live mass decreases weakly along each run. -/
theorem antitone_currentMass (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) :
    Antitone (currentMass M n ω) := by
  apply antitone_nat_of_succ_le
  intro k
  apply Finset.sup'_le
  intro i _
  simp only [live, Function.update_apply]
  split
  · exact (mass_birth_le_deleted M n ω k).trans_eq (mass_deleted_succ M n ω k)
  · exact mass_live_le_currentMass M n ω k i

/-- The revealed mass starts at one, then follows the preceding current cutoff. -/
theorem antitone_revealedMass (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) :
    Antitone (revealedMass M n ω) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt]
  cases k with
  | zero => exact Finset.sup'_le _ _ fun _ _ => MeasureTheory.measureReal_le_one
  | succ k =>
    rw [ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt]
    exact antitone_currentMass M n ω (Nat.le_succ k)

/-- Any earlier deletion has mass at least the current maximum. -/
theorem currentMass_le_mass_deleted (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {j k : ℕ} (hj : j < k) : currentMass M n ω k ≤ M.mass (deleted M.toSamplerData n ω (j+1)) := by
  rw [mass_deleted_succ]
  exact antitone_currentMass M n ω hj.le

/-- Historical and live tests agree on the strict sublevel of the current cutoff,
including every occurrence of a repeated site. -/
theorem recordMean_cutTest_currentMass (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (f : Point d → ℝ) :
    recordMean M n ω k (cutTest M (currentMass M n ω k) f) =
      liveMean M.toSamplerData n ω k (cutTest M (currentMass M n ω k) f) := by
  rw [recordMean_eq_liveMean_add_deleted]
  have hz : ∀ j ∈ Finset.range k, cutTest M (currentMass M n ω k) f
      (deleted M.toSamplerData n ω (j+1)) = 0 :=
    fun j hj => ite_eq_right (currentMass_le_mass_deleted M n ω (Finset.mem_range.mp hj)).not_gt
  rw [Finset.sum_eq_zero hz, zero_div, add_zero]

/-- The live mean is the strict historical trim plus the actual contribution of live
labels tied at the cutoff. No distributional assumption on the boundary labels is needed. -/
theorem liveMean_eq_recordMean_cut_add_boundary (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ) :
    liveMean M.toSamplerData n ω k f =
      recordMean M n ω k (cutTest M (currentMass M n ω k) f) +
      liveMean M.toSamplerData n ω k (fun x => if M.mass x = currentMass M n ω k then f x else 0) := by
  rw [recordMean_cutTest_currentMass]
  unfold liveMean
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases (mass_live_le_currentMass M n ω k i).lt_or_eq with h | h
  · simp [cutTest, h, h.ne]
  · simp [cutTest, h]

/-- A closed mass sublevel contains at least one unit of the historical record functional
precisely when it reaches the current cutoff, the Nth order statistic counted with ties. -/
theorem one_le_recordMean_closedCut_iff (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (a : ℝ) :
    1 ≤ recordMean M n ω k (fun x => if M.mass x ≤ a then 1 else 0) ↔ currentMass M n ω k ≤ a := by
  let f (x : Point d) : ℝ := if M.mass x ≤ a then 1 else 0
  let X := live M.toSamplerData n ω k
  change 1 ≤ recordMean M n ω k f ↔ _
  rw [recordMean_eq_liveMean_add_deleted]
  by_cases ha : currentMass M n ω k ≤ a
  · have hall (i : Label n) : f (X i) = 1 :=
      ite_eq_left ((mass_live_le_currentMass M n ω k i).trans ha)
    have hm : liveMean M.toSamplerData n ω k f = 1 := by
      change (∑ i, f (X i)) / (n + 2 : ℝ) = 1
      simp [hall, show (n + 2 : ℝ) ≠ 0 by positivity]
    have hn (x : Point d) : 0 ≤ f x := by dsimp [f]; split <;> norm_num
    rw [hm]
    exact ⟨fun _ => ha, fun _ => le_add_of_nonneg_right (div_nonneg
      (Finset.sum_nonneg fun _ _ => hn _) (by unfold population; positivity))⟩
  · have hz : ∀ j ∈ Finset.range k, f (deleted M.toSamplerData n ω (j+1)) = 0 :=
      fun j hj => ite_eq_right (not_le.mpr ((lt_of_not_ge ha).trans_le
        (currentMass_le_mass_deleted M n ω (Finset.mem_range.mp hj))))
    rw [Finset.sum_eq_zero hz, zero_div, add_zero]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Label n))
      (fun j => M.mass (X j))
    have hbad : a < M.mass (X i) := hi ▸ (lt_of_not_ge ha : a < currentMass M n ω k)
    have hsum : (∑ j, f (X j)) < ∑ _ : Label n, (1 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro j _
        dsimp [f]
        split <;> norm_num
      · exact ⟨i, Finset.mem_univ i, by simp [f, hbad.not_ge]⟩
    have hm : liveMean M.toSamplerData n ω k f < 1 :=
      (div_lt_one (by positivity : (0 : ℝ) < n + 2)).mpr (by simpa using hsum)
    exact ⟨fun h => (hm.not_ge h).elim, fun h => (ha h).elim⟩

/-- The historical mass strictly below its trimming boundary is less than one
because at least one of the N live labels attains the maximum. -/
theorem recordMean_strictCut_currentMass_lt_one (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    recordMean M n ω k (cutTest M (currentMass M n ω k) (fun _ => 1)) < 1 := by
  rw [recordMean_cutTest_currentMass]
  let X := live M.toSamplerData n ω k
  let q := currentMass M n ω k
  change (∑ j, cutTest M q (fun _ => 1) (X j)) / (n + 2 : ℝ) < 1
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Label n))
    (fun j => M.mass (X j))
  have heq : q = M.mass (X i) := hi
  apply (div_lt_one (by positivity)).mpr
  calc
    _ < ∑ _ : Label n, (1 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro j _
        dsimp [cutTest]
        split <;> norm_num
      · exact ⟨i, Finset.mem_univ i, by simp [cutTest, heq]⟩
    _ = _ := by simp

end NestedSampling
