module

public import ParticleFamilyTransfer
public import ParticleClockFit
public import PosteriorStudentization

/-! # Founder concentration for a positive limiting contrast variance

A single fourth-moment bound per family suffices. The event of a zero
denominator is tracked separately from the concentration tail.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {H B V : ℝ}

/-- Each share is zero when the sum of squares is zero. -/
def founderShare {n : ℕ} (s : Label n → ℝ) (a : Label n) :=
  s a ^ 2 / ∑ b, s b ^ 2

def founderConcentration {n : ℕ} (s : Label n → ℝ) :=
  ∑ a, founderShare s a ^ 2

theorem founderConcentration_eq {n : ℕ} (s : Label n → ℝ) :
    population n * founderConcentration s =
      ((∑ a, s a ^ 4) / population n) / ((∑ a, s a ^ 2) / population n) ^ 2 := by
  have hn : 0 < population n := by unfold population; positivity
  simp only [founderConcentration,founderShare,div_pow,← pow_mul,← Finset.sum_div]
  norm_num
  rw [div_div_eq_mul_div,← mul_div_assoc]
  congr 1
  field_simp

/-- The sum of squared shares is Oₚ(1/N) under the original row laws.
The constant can depend on the envelope, limiting variance and tail level. -/
theorem founderConcentration_rate (hH : 0 ≤ H)
    (s : (n : ℕ) → Noise M.toSamplerData n → Label n → ℝ)
    (hb : ∀ n ω a, |s n ω a| ≤ B * familyRecordCount S n (completed n H) a ω)
    (hv : 0 < V)
    (hc : PosteriorConsistent M (fun n ω => (∑ a, s n ω a ^ 2) / population n) V) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | (∑ a, s n ω a ^ 2) = 0}) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | K ≤ population n * founderConcentration (s n ω)} ≤ ε := by
  let μ := runLaw M.toSamplerData
  let v n ω := (∑ a, s n ω a ^ 2) / population n
  let bad n := {ω | V / 2 ≤ |v n ω - V|}
  have ht : Tendsto (fun n => μ n (bad n)) atTop (𝓝 0) := hc.tends _ (half_pos hv)
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    intro n
    apply measure_mono
    intro ω hω
    change (∑ a, s n ω a ^ 2) = 0 at hω
    simp only [bad,mem_ofPred_eq,v,hω,zero_div,zero_sub,abs_neg,abs_of_pos hv]
    exact half_le_self hv.le
  intro ε hε
  let R := Real.exp (2*H*(2^(4:ℕ)-1)) / (ε/2)
  have hR : 0 < R := by unfold R; positivity
  let K := B^4 * R / (V/2)^2 + 1
  refine ⟨K,by unfold K; positivity,?_⟩
  have ht' : Tendsto (fun n => (μ n).real (bad n)) atTop (𝓝 0) := by
    simpa [Measure.real,Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  filter_upwards [ht'.eventually (gt_mem_nhds (half_pos hε))] with n hn
  let X := familyEnvelope S H 4 n
  have hx : (μ n).real {ω | R ≤ X ω} ≤ ε/2 := by
    obtain ⟨hi,he⟩ := familyRecordCount_average_moments S hH 4 n
    apply (mul_le_mul_iff_right₀ hR).mp
    apply (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ (familyEnvelope_nonneg S H 4 n)) hi R).trans
    exact he.trans_eq (div_mul_cancel₀ _ (half_pos hε).ne').symm
  apply le_trans _ ((measureReal_union_le (μ := μ n) (bad n) {ω | R ≤ X ω}).trans
    ((add_le_add hn.le hx).trans_eq (add_halves ε)))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  change K ≤ population n * founderConcentration (s n ω) at hω
  by_contra! h
  have hv' : V/2 ≤ v n ω := by
    have ha : |v n ω - V| < V/2 := lt_of_not_ge fun hm => h (Or.inl hm)
    linarith [(abs_lt.mp ha).1]
  have hx' : X ω ≤ R := (lt_of_not_ge fun hm => h (Or.inr hm)).le
  have hn' : 0 < population n := by unfold population; positivity
  have hb' : (∑ a, s n ω a ^ 4) / population n ≤ B^4 * R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hx' (by positivity))
    unfold X familyEnvelope
    rw [← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hn'.le
    refine Finset.sum_le_sum fun a _ => ?_
    simpa only [mul_pow,Even.pow_abs (show Even (4:ℕ) from ⟨2,rfl⟩)] using
      pow_le_pow_left₀ (abs_nonneg _) (hb n ω a) 4
  rw [founderConcentration_eq] at hω
  have hh : K ≤ B^4 * R / (V/2)^2 := by
    change K ≤ _ / (v n ω)^2 at hω
    apply hω.trans
    apply (div_le_div_of_nonneg_right hb' (sq_nonneg _)).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (half_pos hv).le hv' 2)
  unfold K at hh
  linarith

end ParticleReview
