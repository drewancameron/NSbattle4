module

public import ParticleSectionResponse

/-! # A common mean square bound on a short window of completed events

Control both endpoints by the same martingale maximum. The drift
increments need only have a common second moment bound at deterministic
indices. Neither the drift nor the choice of endpoint needs to be adapted. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing

variable {U : Type} [m : MeasurableSpace U] (P : Measure U)

private theorem square_drift_sum (D : ℕ → U → ℝ) (I : Finset ℕ) {C : ℝ}
    (h : ∀ i ∈ I, MemLp (D i) 2 P ∧ (∫ ω, (D i ω)^2 ∂P) ≤ C) :
    let A := fun ω => ∑ i ∈ I, |D i ω|
    MemLp A 2 P ∧ (∫ ω, (A ω)^2 ∂P) ≤ (I.card:ℝ)^2 * C := by
  intro A
  have hA : MemLp A 2 P := memLp_finsetSum I (f := fun i ω => |D i ω|) fun i hi =>
    (h i hi).1.norm
  have hi (i) (hI : i ∈ I) : Integrable (fun ω => (D i ω)^2) P :=
    (h i hI).1.integrable_sq
  have hcs (ω : U) : (A ω)^2 ≤ (I.card:ℝ) * ∑ i ∈ I, (D i ω)^2 := by
    simpa [A] using Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => |D i ω|)
  refine ⟨hA, (integral_mono hA.integrable_sq
    ((integrable_finsetSum I hi).const_mul _) hcs).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum I hi,sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact (Finset.sum_le_sum fun i hI => (h i hI).2).trans_eq (by simp)

private theorem square_window_pair {A B : U → ℝ} {a b : ℝ}
    (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (ha : (∫ ω, (A ω)^2 ∂P) ≤ a) (hb : (∫ ω, (B ω)^2 ∂P) ≤ b) :
    (∫ ω, (A ω + B ω)^2 ∂P) ≤ 2 * a + 2 * b := by
  refine (integral_mono (hA.add hB).integrable_sq
    ((hA.integrable_sq.const_mul 2).add (hB.integrable_sq.const_mul 2)) ?_).trans ?_
  · intro ω
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (A ω - B ω)]
  · simp only [Pi.add_apply]
    rw [integral_add (hA.integrable_sq.const_mul 2) (hB.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul]
    linarith

/-- A single majorant for all endpoints in the window about the
deterministic horizon, including windows that extend to the initial cloud. -/
theorem section_square_window [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) (Y : ℕ → U → ℝ)
    (hm : ∀ j, Measurable[ℱ (j+1)] (Y j)) (hb : ∀ j ω, |Y j ω| ≤ 2)
    (hc : ∀ j, P[Y j | ℱ j] =ᵐ[P] 0)
    (D : ℕ → U → ℝ) (n : ℕ) {H C δ : ℝ} (hH : 0 ≤ H) (hC : 0 < C)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hN : 1 ≤ population n * δ)
    (hi : ∀ j ≤ NestedSampling.completed n (H+1),
      MemLp (D j) 2 P ∧ (∫ ω, (D j ω)^2 ∂P) ≤ C) :
    ∃ M : U → ℝ, MemLp M 2 P ∧ (∫ ω, (M ω)^2 ∂P) ≤ (384 + 18 * C) * δ ∧
      ∀ ω (j : ℕ), |(j:ℝ) / population n - H| < δ →
        let k := NestedSampling.completed n H
        |((∑ i ∈ Finset.range j, Y i ω) - (∑ i ∈ Finset.range k, Y i ω)) /
          Real.sqrt (population n)| +
        |((∑ i ∈ Finset.range j, D i ω) - (∑ i ∈ Finset.range k, D i ω)) /
          population n| ≤ M ω := by
  let l := NestedSampling.completed n (H-δ)
  let r := NestedSampling.completed n (H+δ)
  let k := NestedSampling.completed n H
  have hn : 0 < population n := by unfold population; positivity
  have hl : l ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hn.le)
  have hr : k ≤ r := Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hn.le)
  have hr' : r ≤ NestedSampling.completed n (H+1) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hn.le)
  have hw : ((r-l : ℕ) : ℝ) ≤ 3 * population n * δ := by
    rw [Nat.cast_sub (hl.trans hr)]
    have h₁ : (r:ℝ) ≤ population n * (H+δ) := Nat.floor_le (by positivity)
    have h₂ : population n * (H-δ) < (l:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  obtain ⟨M,hM,h₂,hmax⟩ := window_maximal P ℱ Y hm hb hc l r
  let A (ω : U) := 2 * M ω / Real.sqrt (population n)
  have hA : MemLp A 2 P := by
    simpa only [A,div_eq_mul_inv] using (hM.const_mul 2).mul_const (Real.sqrt (population n))⁻¹
  have ha : (∫ ω, (A ω)^2 ∂P) ≤ 192 * δ := by
    simp only [A,div_pow,mul_pow,Real.sq_sqrt hn.le,integral_div,integral_const_mul]
    rw [div_le_iff₀ hn]
    linarith only [h₂,hw]
  let B (ω : U) := (∑ i ∈ Finset.Ico l r, |D i ω|) / population n
  obtain ⟨hiB,hsB⟩ := square_drift_sum P D (Finset.Ico l r) (C := C)
    (fun i h => hi i ((Finset.mem_Ico.mp h).2.le.trans hr'))
  have hB : MemLp B 2 P := by
    simpa only [B,div_eq_mul_inv] using hiB.mul_const (population n)⁻¹
  have hb' : (∫ ω, (B ω)^2 ∂P) ≤ 9 * C * δ := by
    simp only [B,div_pow,integral_div]
    rw [div_le_iff₀ (sq_pos_of_pos hn)]
    rw [Nat.card_Ico] at hsB
    refine hsB.trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2) hC.le).trans ?_)
    have hδ' : δ^2 ≤ δ := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hδ' (show 0 ≤ C * population n ^ 2 by positivity)]
  refine ⟨fun ω => A ω + B ω, hA.add hB,
    (square_window_pair P hA hB ha hb').trans_eq (by ring), ?_⟩
  intro ω j hj
  dsimp only
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hj
  have hjl : l ≤ j := by
    have hle : population n * (H-δ) ≤ (j:ℝ) := (le_div_iff₀' hn).mp (by linarith)
    simpa [l,NestedSampling.completed] using Nat.floor_mono hle
  have hjr : j ≤ r := Nat.le_floor ((div_le_iff₀' hn).mp (by linarith))
  refine add_le_add ?_ ?_
  · rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr hn)]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [two_mul]
    exact (abs_sub_le _ (∑ i ∈ Finset.range l, Y i ω) _).trans (add_le_add
      (hmax ω _ hjl hjr) ((abs_sub_comm _ _).trans_le (hmax ω _ hl hr)))
  · rw [abs_div,abs_of_pos hn]
    refine div_le_div_of_nonneg_right ?_ hn.le
    have diff (a b : ℕ) (hla : l ≤ a) (hab : a ≤ b) (hbr : b ≤ r) :
        |(∑ i ∈ Finset.range b, D i ω) - (∑ i ∈ Finset.range a, D i ω)| ≤
          ∑ i ∈ Finset.Ico l r, |D i ω| := by
      rw [← Finset.sum_Ico_eq_sub _ hab]
      exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico hla hbr) (fun _ _ _ => abs_nonneg _))
    rcases le_total k j with h|h
    · exact diff k j hl h hjr
    · rw [abs_sub_comm]
      exact diff j k hjl h hr

end ParticleReview.Growing
