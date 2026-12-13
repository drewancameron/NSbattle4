module

public import EvidencePrefixVariance
public import BirthNoiseLimit

/-! # Finite evaluation of recorded-prefix variance for event-indexed fits -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d n k : ℕ}

/-- On the cell starting at event j use its post-replacement cloud and the
test fitted for that cell. The initial term also appears separately in G5.61.
Only the recorded prefix and finitely many evaluations of G are needed. -/
def prefixGridVariance (G : EvidencePrefix d n k → ℕ → Point d → ℝ)
    (p : EvidencePrefix d n k) : ℝ :=
  prefixLiveVariance p 0 (G p 0) +
    (∑ j ∈ Finset.range k, prefixLiveVariance p j (G p j)) / population n

@[simp] theorem prefixGridVariance_zero (G : EvidencePrefix d n 0 → ℕ → Point d → ℝ)
    (p : EvidencePrefix d n 0) :
    prefixGridVariance G p = prefixLiveVariance p 0 (G p 0) := by
  simp [prefixGridVariance]

theorem measurable_prefixGridVariance {G : EvidencePrefix d n k → ℕ → Point d → ℝ}
    (hG : ∀ j, Measurable (fun z : EvidencePrefix d n k × Point d => G z.1 j z.2)) :
    Measurable (prefixGridVariance G) := by
  have hm (j : ℕ) : Measurable (fun p => prefixLiveVariance p j (G p j)) := by
    apply measurable_prefixLiveVariance (f := fun p => G p j) measurable_id measurable_const
    convert hG j using 1
    funext z
    rfl
  exact (hm 0).add ((Finset.measurable_fun_sum _ fun j _ => hm j).div_const _)

/-- A fit indexed by completed events gives a jointly measurable response
on continuous time by evaluating it at the current grid cell. -/
theorem measurable_prefixGridResponse {G : EvidencePrefix d n k → ℕ → Point d → ℝ}
    (hG : ∀ j, Measurable (fun z : EvidencePrefix d n k × Point d => G z.1 j z.2)) :
    Measurable (fun z : (EvidencePrefix d n k × ℝ) × Point d => G z.1.1 (completed n z.1.2) z.2) := by
  have h : Measurable (fun z : (EvidencePrefix d n k × Point d) × ℕ => G z.1.1 z.2 z.1.2) :=
    measurable_from_prod_countable_left hG
  have hj : Measurable (fun z : (EvidencePrefix d n k × ℝ) × Point d => completed n z.1.2) :=
    (measurable_const.mul (measurable_snd.comp measurable_fst)).nat_floor
  exact h.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk hj)

/-- Exact identity at k/N. The terminal event contributes no extra cell.
No measurability or boundedness of G is needed for this finite identity. -/
theorem prefixEvidenceVariance_eq_grid (G : EvidencePrefix d n k → ℕ → Point d → ℝ)
    (p : EvidencePrefix d n k) :
    prefixEvidenceVariance (fun q s => G q (completed n s)) p = prefixGridVariance G p := by
  let V := fun j => prefixLiveVariance p j (G p j)
  have hN : 0 < population n := by unfold population; positivity
  have hH : 0 ≤ (k : ℝ) / population n := by positivity
  have he := integral_completed_step n V hH
  rw [intervalIntegral.integral_of_le hH, integral_Ioc_eq_integral_Ioo, completed_grid,
    mul_div_cancel₀ _ hN.ne', sub_self, zero_mul, add_zero] at he
  unfold prefixEvidenceVariance prefixGridVariance
  simp only [show completed n 0 = 0 by simp [completed]]
  exact congrArg (prefixLiveVariance p 0 (G p 0) + ·) he

theorem prefixGridVariance_eq_recorded (M : Model d) (ω : Noise M.toSamplerData n)
    (G : EvidencePrefix d n k → ℕ → Point d → ℝ) :
    let p := recordedEvidencePrefix M.toSamplerData n k ω
    prefixGridVariance G p = recordedLiveVariance M n ω 0 (G p 0) +
      recordedBirthVariance M n ω ((k : ℝ)/population n) (fun s => G p (completed n s)) := by
  intro p
  rw [← prefixEvidenceVariance_eq_grid, prefixEvidenceVariance_eq M ω,
    show completed n 0 = 0 by simp [completed]]

/-- On a physical prefix every reconstructed cloud is an empirical
probability measure. The fit may depend on all the recorded positions. -/
theorem prefixGridVariance_nonneg_recorded (D : SamplerData d) (ω : Noise D n)
    (G : EvidencePrefix d n k → ℕ → Point d → ℝ) :
    0 ≤ prefixGridVariance G (recordedEvidencePrefix D n k ω) := by
  have hv (j : ℕ) (hj : j ≤ k) (f : Point d → ℝ) :
      0 ≤ prefixLiveVariance (recordedEvidencePrefix D n k ω) j f := by
    rw [prefixLiveVariance_eq D ω hj, testCov, sub_nonneg]
    unfold liveMean
    field_simp
    simpa [Label, sq, mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Label n => f (live D n ω j i)) (fun _ => (1:ℝ))
  exact add_nonneg (hv 0 (Nat.zero_le _) _) (div_nonneg
    (Finset.sum_nonneg fun j hj => hv j (Finset.mem_range.mp hj).le _)
    (by unfold population; positivity))

end NestedSampling
