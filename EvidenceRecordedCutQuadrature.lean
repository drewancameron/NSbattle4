module

public import EvidenceRecordedCalibration

/-! # Using fitted strict cuts on the particles that fitted them

A bound on the empirical distribution function controls the number of
original particles whose inclusion changes. The weights may depend on the
entire run. The comparison holds simultaneously for all target masses.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology
namespace NestedSampling
open EvidenceCalibration
variable {d n : ℕ}

private def strictAverage (z : Label n → ℝ) (u : ℝ) (g : Label n → ℝ) : ℝ :=
  (∑ i, if z i < u then g i else 0) / population n

private theorem strictAverage_one {z : Label n → ℝ} {δ u : ℝ} (hδ : 0 < δ)
    (hG : ∀ v ∈ Icc (0 : ℝ) 1, |cdf z v - v| ≤ δ) (hu : u ∈ Icc 0 1) :
    u-2*δ ≤ strictAverage z u (fun _ => 1) ∧ strictAverage z u (fun _ => 1) ≤ u+δ := by
  have hn : 0 < population n := by unfold population; positivity
  have hc (v : ℝ) : cdf z v = (∑ i, if z i ≤ v then (1 : ℝ) else 0) / population n := by
    simp only [cdf, population, Nat.cast_add, Nat.cast_ofNat, Finset.sum_boole]
  constructor
  · by_cases h : δ ≤ u
    · have hv : u-δ ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr h, by linarith [hu.2]⟩
      have hlo := (abs_le.mp (hG _ hv)).1
      have hmono : cdf z (u-δ) ≤ strictAverage z u (fun _ => 1) := by
        rw [hc, strictAverage]
        apply div_le_div_of_nonneg_right _ hn.le
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> norm_num
        linarith
      linarith
    · have hpos : 0 ≤ strictAverage z u (fun _ => 1) := by
        unfold strictAverage
        exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) hn.le
      linarith
  · have hhi := (abs_le.mp (hG _ hu)).2
    have hmono : strictAverage z u (fun _ => 1) ≤ cdf z u := by
      rw [hc, strictAverage]
      apply div_le_div_of_nonneg_right _ hn.le
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> norm_num
      linarith
    linarith

private theorem strictAverage_ordered {z : Label n → ℝ} {u v B : ℝ} (huv : u ≤ v)
    {g : Label n → ℝ} (hg : ∀ i, |g i| ≤ B) :
    |strictAverage z v g - strictAverage z u g| ≤
      B * (strictAverage z v (fun _ => 1) - strictAverage z u (fun _ => 1)) := by
  have hn : 0 < population n := by unfold population; positivity
  unfold strictAverage
  rw [← sub_div, ← sub_div, abs_div, abs_of_pos hn, ← mul_div_assoc,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ hn.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  by_cases hu : z i < u
  · simp [hu, hu.trans_le huv]
  · by_cases hv : z i < v
    · simpa [hu, hv] using hg i
    · simp [hu, hv]

/-- Deterministic simultaneous substitution on the fitting particles, including
weights selected using these very particles. -/
theorem recordedCutQuadrature_sub_level_le (M : Model d) (X : Label n → Point d) {δ B : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B)
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, |cdf (M.mass ∘ X) u - u| ≤ δ)
    {a c : ℝ} (ha : a ∈ Icc 0 1) (hc : c ∈ Icc 0 1) (g : Label n → ℝ) (hg : ∀ i, |g i| ≤ B) :
    |((∑ i, if recordedPotentialCut (M.V ∘ X) a (M.V (X i)) then g i else 0) / population n) -
      ((∑ i, if M.mass (X i) < c then g i else 0) / population n)| ≤ B*(4*δ + |a-c|) := by
  simp only [recordedPotentialCut_iff M X ha, fittedCut_iff]
  let b := fittedMass M X a
  change |strictAverage (M.mass ∘ X) b g - strictAverage (M.mass ∘ X) c g| ≤ _
  have hb := fittedMass_mem_Icc M X a
  have hd := abs_le.mp (abs_fittedMass_sub_le M X (by omega) hG ha)
  have h₁ := strictAverage_one hδ hG hc
  have h₂ := strictAverage_one hδ hG hb
  change b-2*δ ≤ _ ∧ _ ≤ b+δ at h₂
  change -δ ≤ b-a ∧ b-a ≤ δ at hd
  have hdist := abs_le.mp (le_refl |a-c|)
  rcases le_total c b with h | h
  · exact (strictAverage_ordered h hg).trans (mul_le_mul_of_nonneg_left (by linarith) hB)
  · rw [abs_sub_comm]
    exact (strictAverage_ordered h hg).trans (mul_le_mul_of_nonneg_left (by linarith) hB)

/-- Deterministic simultaneous substitution on the fitting particles, including
weights selected using these very particles. -/
theorem recordedCutQuadrature_sub_le (M : Model d) (X : Label n → Point d) {δ B : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B)
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, |cdf (M.mass ∘ X) u - u| ≤ δ)
    {a : ℝ} (ha : a ∈ Icc 0 1) (g : Label n → ℝ) (hg : ∀ i, |g i| ≤ B) :
    |((∑ i, if recordedPotentialCut (M.V ∘ X) a (M.V (X i)) then g i else 0) / population n) -
      ((∑ i, if M.mass (X i) < a then g i else 0) / population n)| ≤ B*(4*δ) := by
  simpa using recordedCutQuadrature_sub_level_le M X hδ hB hG ha ha g hg

/-- Uniform empirical cut replacement in outer probability on the original
run law. Neither the target mass nor the bounded weights need be independent
of the fitting sample. -/
theorem recordedCutQuadrature_sub_consistent (M : Model d) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ∃ a ∈ Icc (0 : ℝ) 1, ∃ g : Label n → ℝ, (∀ i, |g i| ≤ B) ∧
        ε ≤ |((∑ i, if recordedPotentialCut (M.V ∘ ω.1) a (M.V (ω.1 i)) then g i else 0) / population n) -
          ((∑ i, if M.mass (ω.1 i) < a then g i else 0) / population n)|}) atTop (𝓝 0) := by
  let δ := ε/(8*(B+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : B*(4*δ) < ε := by
    have hid : δ * (8*(B+1)) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith [mul_nonneg hB hδ.le]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((cdf_consistent M hδ).comp (tendsto_add_atTop_nat 2)) (fun _ => bot_le)
  intro n
  let E := {X : Label n → Point d | ∃ u ∈ Icc (0 : ℝ) 1, δ ≤ |cdf (M.mass ∘ X) u-u|}
  apply (measure_mono ?_).trans (recordedInitial_outer_le M n E)
  rintro ω ⟨a,ha,g,hg,he⟩
  by_contra hc
  have hG (u) (hu : u ∈ Icc (0 : ℝ) 1) : |cdf (M.mass ∘ ω.1) u - u| ≤ δ :=
    le_of_not_ge fun h => hc ⟨u,hu,h⟩
  exact (not_lt_of_ge he) ((recordedCutQuadrature_sub_le M ω.1 hδ hB hG ha g hg).trans_lt hsmall)

end NestedSampling
