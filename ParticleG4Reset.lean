module
public import ParticleFamilyRecord

/-! # G4. Ancestry from a deterministic reset in the original row -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Label of the ancestor at event b, with identity labels until b. -/
def resetFamily (n : ℕ) (ω : Noise M.toSamplerData n) (b : ℕ) : ℕ → Label n → Label n
  | 0 => id
  | k+1 => if b ≤ k then
      Function.update (resetFamily n ω b k) (victimLabel S n k ω)
        (resetFamily n ω b k (parentLabel S n k ω))
    else id

/-- Marks summed over the live descendants of slot a at reset. -/
def resetLive (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :=
  ∑ i : Label n, (if resetFamily S n ω b k i = a then (1:ℝ) else 0) * f (S.live n ω k i)

theorem resetFamily_of_le (n : ℕ) (ω : Noise M.toSamplerData n) {b k : ℕ} (h : k ≤ b) :
    resetFamily S n ω b k = id := by
  cases k with
  | zero => rfl
  | succ k => rw [resetFamily, ite_eq_right (by omega)]

theorem resetFamily_succ (n : ℕ) (ω : Noise M.toSamplerData n) {b k : ℕ} (h : b ≤ k) :
    resetFamily S n ω b (k+1) = Function.update (resetFamily S n ω b k) (victimLabel S n k ω)
      (resetFamily S n ω b k (parentLabel S n k ω)) := by rw [resetFamily, ite_eq_left h]

theorem resetFamily_zero (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    resetFamily S n ω 0 k = family S n ω k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [resetFamily_succ S n ω (Nat.zero_le k), ih]; rfl

theorem resetLive_self (n b : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    resetLive S n b b a ω f = f (S.live n ω b a) := by
  simp [resetLive, resetFamily_of_le S n ω (le_refl b), ite_mul]

theorem measurable_resetFamily (n b k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n k] (fun ω => resetFamily S n ω b k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    by_cases hb : b ≤ k
    · simp only [resetFamily_succ S n _ hb]
      have hi := (measurable_victimLabel S n k).mono
        (deletionSigma_le_completed_succ M.toSamplerData n k) le_rfl
      have ha := ih.mono ((completedFiltration M.toSamplerData n).mono k.le_succ) le_rfl
      exact (measurable_of_countable (fun p : (Label n → Label n) × Label n × Label n =>
        Function.update p.1 p.2.1 (p.1 p.2.2))).comp
          (ha.prodMk (hi.prodMk (measurable_parentLabel S n k)))
    · simp only [resetFamily_of_le S n _ (show k+1 ≤ b by omega)]
      exact measurable_const

theorem measurable_resetLive (n b k : ℕ) (a : Label n) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω => resetLive S n b k a ω f) := by
  have hm := (measurable_resetFamily S n b k).mono ((completedFiltration M.toSamplerData n).le _) le_rfl
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact ((measurable_of_countable (fun g : Label n → Label n =>
    if g i = a then (1:ℝ) else 0)).comp hm).mul
    (hf.comp ((measurable_pi_apply i).comp (S.measurable_live n k)))

end ParticleReview
