module

public import EvidenceAnchorVariance
public import EvidenceEmpiricalGridHorizon
public import EvidenceGridFitLimit

/-! # G5.61 from a single cloud of prior anchors

The same initial cloud fits the finite-MH response and supplies each outer
conditional variance. At time zero every anchor is admitted. The finite sum
uses its own population size for the quantile cuts, time grid and divisor.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace NestedSampling
variable {d m l : ℕ}

/-- The event-grid response can be evaluated without any birth positions. -/
def anchorGridResponse (M : Model d) {n : ℕ} (X : Label n → Point d) (k j : ℕ)
    (x : Point d) : ℝ :=
  r ((j : ℝ) / population n) * M.likelihood x + empiricalGridCorrection M X (k-j) j x

/-- The separate initial term and left-endpoint variance sum in G5.61. -/
def anchorGridVariance (M : Model d) (n k : ℕ) (X : Label n → Point d)
    (f : ℕ → Point d → ℝ) : ℝ :=
  let v := fun j : ℕ => anchorCutVariance M X (r ((j : ℝ) / population n)) (f j)
  v 0 + (∑ j ∈ Finset.range k, v j) / population n

/-- A variance estimate determined by one initial cloud and its terminal grid index. -/
def anchorEvidenceVariance (M : Model d) (n k : ℕ) (X : Label n → Point d) : ℝ :=
  anchorGridVariance M n k X (anchorGridResponse M X k)

theorem anchorEvidenceVariance_nonneg (M : Model d) (n k : ℕ) (X : Label n → Point d) :
    0 ≤ anchorEvidenceVariance M n k X :=
  add_nonneg (anchorCutVariance_nonneg ..) (div_nonneg
    (Finset.sum_nonneg fun _ _ => anchorCutVariance_nonneg ..) (by unfold population; positivity))

/-- Every anchor is admitted at mass one. The event-zero estimate is exactly
the initial likelihood variance with the anchor population divisor. -/
@[simp] theorem anchorEvidenceVariance_zero (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) :
    anchorEvidenceVariance M n 0 ω.1 = initialEvidenceVariance M n ω := by
  have hmean (f : Point d → ℝ) : anchorCutMean M ω.1 1 f = liveMean M.toSamplerData n ω 0 f := by
    have hN : (n : ℝ) + 2 ≠ 0 := by positivity
    simp [anchorCutMean, recordedCutAverage, recordedPotentialCut, liveMean, live, Label, population, hN]
  have hf : anchorGridResponse M ω.1 0 0 = M.likelihood := by
    funext x
    simp [anchorGridResponse, empiricalGridCorrection, r]
  simp [anchorEvidenceVariance, anchorGridVariance, hf, r, anchorCutVariance, testCov, hmean,
    initialEvidenceVariance, sq]

theorem measurable_anchorEvidenceVariance (M : Model d) (n k : ℕ) :
    Measurable (anchorEvidenceVariance M n k) := by
  have hv (j : ℕ) : Measurable (fun X : Label n → Point d =>
      anchorCutVariance M X (r ((j : ℝ)/population n)) (anchorGridResponse M X k j)) := by
    apply measurable_anchorCutVariance M measurable_id measurable_const
    intro i
    exact ((M.toSamplerData.likelihood_measurable.comp (measurable_pi_apply i)).const_mul _).add
      (measurable_empiricalGridCorrection M (k-j) j measurable_id (measurable_pi_apply i))
  exact (hv 0).add ((Finset.measurable_fun_sum _ fun j _ => hv j).div_const _)

private theorem anchorGridResponse_bound (M : Model d) {n : ℕ}
    (X : Label n → Point d) (k j : ℕ) (x : Point d) :
    |anchorGridResponse M X k j x| ≤ Real.exp ((k : ℝ)/population n) :=
  abs_empiricalGridResponse_le M n k (X, 0, X) j x

/-- Pathwise control of the fit when its terminal index changes on the same
cloud. The constant is uniform in the number of anchors and the fitted cuts. -/
theorem anchorEvidenceVariance_horizon_bound (M : Model d) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (X : Label n → Point d) (k l : ℕ),
      (k:ℝ)/population n ≤ U → (l:ℝ)/population n ≤ U →
        |anchorEvidenceVariance M n k X - anchorEvidenceVariance M n l X| ≤
          C*|(k:ℝ)/population n - (l:ℝ)/population n| := by
  let B := Real.exp U
  have hB : 0 < B := Real.exp_pos _
  refine ⟨(1+U)*(4*B*B) + 2*B^2, by positivity, ?_⟩
  intro n X k l hk hl
  wlog hkl : l ≤ k generalizing k l
  · rw [abs_sub_comm, abs_sub_comm ((k:ℝ)/population n)]
    exact this l k hl hk (le_of_not_ge hkl)
  have hb {i : ℕ} (hi : (i:ℝ)/population n ≤ U) (j : ℕ) (x : Point d) :
      |anchorGridResponse M X i j x| ≤ B :=
    (anchorGridResponse_bound M X i j x).trans (Real.exp_le_exp.mpr hi)
  unfold anchorEvidenceVariance anchorGridVariance
  refine grid_sum_change (A := 4*B*B) (B := 2*B^2) (by unfold population; positivity)
    (by positivity) (fun j => anchorCutVariance M X (r ((j:ℝ)/population n)) (anchorGridResponse M X k j))
    (fun j => anchorCutVariance M X (r ((j:ℝ)/population n)) (anchorGridResponse M X l j)) hkl hl ?_ ?_
  · intro j hj
    have hd (i : Label n) : |anchorGridResponse M X k j (X i) - anchorGridResponse M X l j (X i)| ≤
        B * |(k:ℝ)/population n - (l:ℝ)/population n| :=
      abs_empiricalGridResponse_horizon_sub_le M (X, (0 : Fin k → Point d × Point d), X)
        (X, (0 : Fin l → Point d × Point d), X) rfl hk hl (le_min (hj.trans hkl) hj) _
    simpa only [mul_assoc] using abs_anchorCutVariance_sub_le M X (r ((j:ℝ)/population n))
      (f := anchorGridResponse M X k j) (g := anchorGridResponse M X l j)
      (fun i => hb hk j (X i)) (fun i => hb hl j (X i)) hd
  · intro j _
    exact abs_anchorCutVariance_le M X _ (f := anchorGridResponse M X k j) (fun i => hb hk j (X i))

/-- On the virtual row itself the anchor-only fit converges at any fixed
nonnegative horizon. The fitting and testing anchors may coincide. -/
theorem anchorEvidenceVariance_consistent (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |anchorEvidenceVariance M n (completed n H) ω.1 -
        limitCov M F H .evidence H .evidence|}) atTop (𝓝 0) := by
  let B := Real.exp H + 1
  let C := (1+H)*(4*B)
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  let η := min 1 ((ε/2)/C)
  have hη : 0 < η := lt_min zero_lt_one (div_pos (half_pos hε) hC)
  have hη1 : η ≤ 1 := min_le_left ..
  have hdε : C*η ≤ ε/2 := (le_div_iff₀' hC).mp (min_le_right ..)
  let f := fun (n j : ℕ) => evidenceResponse M ((j:ℝ)/population n) H
  have ho : Tendsto (fun n => runLaw M.toSamplerData n {ω | ε/2 ≤
      |anchorGridVariance M n (completed n H) ω.1 (f n) - limitCov M F H .evidence H .evidence|})
      atTop (𝓝 0) := anchorOracleVariance_consistent M F hH _ (half_pos hε)
  have hp := (empiricalGridCorrection_consistent M hH η hη).add ho
  rw [add_zero] at hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp (fun _ => bot_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hbad
  by_contra hout
  let k := completed n H
  let N := population n
  let X := ω.1
  have hN : 0 < N := by unfold N population; positivity
  have htime : (k:ℝ)/N ≤ H := (div_le_iff₀ hN).mpr (by
    rw [mul_comm]; exact Nat.floor_le (mul_nonneg hN.le hH))
  have hf (j : ℕ) (hj : j ≤ k) (i : Label n) :
      |anchorGridResponse M X k j (X i) - f n j (X i)| ≤ η := by
    have h : |empiricalGridCorrection M X (k-j) j (X i) -
        evidenceCorrection M ((j:ℝ)/N) H (X i)| < η :=
      lt_of_not_ge (fun he => hout (Or.inl ⟨j,hj,X i,Or.inl ⟨i,rfl⟩,he⟩))
    simpa only [anchorGridResponse, f, evidenceCorrection, N, sub_sub_eq_add_sub,
      add_comm (empiricalGridCorrection _ _ _ _ _)] using h.le
  have hb (j : ℕ) (i : Label n) : |anchorGridResponse M X k j (X i)| ≤ Real.exp H :=
    (anchorGridResponse_bound M X k j (X i)).trans (Real.exp_le_exp.mpr htime)
  let v := fun j : ℕ => anchorCutVariance M X (r ((j:ℝ)/N)) (anchorGridResponse M X k j)
  let w := fun j : ℕ => anchorCutVariance M X (r ((j:ℝ)/N)) (f n j)
  have hd (j : ℕ) (hj : j ≤ k) : |v j - w j| ≤ 4*B*η := by
    refine abs_anchorCutVariance_sub_le M X _ (fun i => (hb j i).trans (by dsimp [B]; linarith))
      (fun i => ?_) (hf j hj)
    have e := abs_sub_le (f n j (X i)) (anchorGridResponse M X k j (X i)) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at e
    exact e.trans ((add_le_add ((hf j hj i).trans hη1) (hb j i)).trans_eq (add_comm ..))
  have hsum : |(∑ j ∈ Finset.range k, v j) - ∑ j ∈ Finset.range k, w j| ≤
      (k:ℝ)*(4*B*η) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j hj =>
      hd j (Finset.mem_range.mp hj).le)).trans_eq (by simp))
  have hnear : |anchorEvidenceVariance M n k X - anchorGridVariance M n k X (f n)| ≤ C*η := by
    change |(v 0 + _/N) - (w 0 + _/N)| ≤ _
    rw [add_sub_add_comm, ← sub_div]
    refine (abs_add_le ..).trans ?_
    rw [abs_div, abs_of_pos hN]
    refine (add_le_add (hd 0 (Nat.zero_le _)) (div_le_div_of_nonneg_right hsum hN.le)).trans ?_
    calc
      _ = 4*B*η + ((k:ℝ)/N)*(4*B*η) := by ring
      _ ≤ 4*B*η + H*(4*B*η) := by gcongr
      _ = C*η := by unfold C; ring
  have hor : |anchorGridVariance M n k X (f n) - limitCov M F H .evidence H .evidence| < ε/2 :=
    lt_of_not_ge fun he => hout (Or.inr he)
  exact (not_lt_of_ge hbad) ((abs_sub_le _ (anchorGridVariance M n k X (f n)) _).trans_lt
    ((add_lt_add_of_le_of_lt (hnear.trans hdε) hor).trans_eq (add_halves ε)))

end NestedSampling
