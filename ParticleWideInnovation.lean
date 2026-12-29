module

public import ParticleGrowingPolygonIncrement
public import ParticleGrowingPolygonDrift
public import ParticleGrowingResidualBound

/-! # The last incomplete cell for a vanishing fraction of deaths

G2T.61 and G4.63 on the individual-child filtration. The cost in
row L² of interpolating a batch innovation is at most 2B√p. Moving the
record from the left endpoint adds a drift term of order p. Both bounds
hold for deterministic marks and times. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Growing.Wide
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Select one batch in the moment bound on the child clock. -/
theorem integral_batchInnovation_sq_le (k : Width n) (j : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ ω, (batchInnovation S k j f ω)^2 ∂runLaw M k) ≤ (width k : ℝ) * (2*B)^2 := by
  let a (i : ℕ) : ℝ := if i = j then 1 else 0
  have ha (i) : a i ∈ Icc (0:ℝ) 1 := by unfold a; split <;> simp
  have h := (weighted_innovation_moments S k hf hb a ha (j+1)).2.1
  simpa [a, ite_mul] using h

def fractionalInnovation (k : Width n) (t : ℝ) (f : Point d → ℝ) (ω : Noise M k) : ℝ :=
  cellFraction k t * batchInnovation S k (completed k t) f ω / Real.sqrt (population n)

/-- The L² bound is uniform over t and over all admissible widths. -/
theorem fractionalInnovation_bound (k : Width n) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    MemLp (fractionalInnovation S k t f) 2 (runLaw M k) ∧
      lpNorm (fractionalInnovation S k t f) 2 (runLaw M k) ≤ Real.sqrt (fraction k) * (2*B) := by
  let j := completed k t
  let X := batchInnovation S k j f
  let a := cellFraction k t / Real.sqrt (population n)
  have hN : 0 < population n := by unfold population; positivity
  have hB := (abs_nonneg _).trans (hb 0)
  have hm : Measurable X := measurable_batchInnovation S k j hf
  have hi : MemLp X 2 (runLaw M k) := .of_bound hm.aestronglyMeasurable _
    (ae_of_all _ (abs_batchInnovation_le S k j hb))
  have he : fractionalInnovation S k t f = a • X := by
    funext ω
    rw [fractionalInnovation, Pi.smul_apply, smul_eq_mul]
    exact (div_mul_eq_mul_div ..).symm
  rw [he]
  refine ⟨hi.const_smul _, ?_⟩
  have hX : lpNorm X 2 (runLaw M k) ≤ Real.sqrt (width k) * (2*B) := by
    apply (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp
    rw [lpNorm_two_sq_eq_integral_sq _ hm, mul_pow, Real.sq_sqrt (by positivity)]
    exact integral_batchInnovation_sq_le S k j hf hb
  have ha : 0 ≤ a := div_nonneg (cellFraction_mem k ht).1 (Real.sqrt_nonneg _)
  rw [lpNorm_const_smul, Real.nnnorm_of_nonneg ha, fraction, Real.sqrt_div (by positivity)]
  apply (mul_le_mul_of_nonneg_left hX ha).trans
  unfold a
  rw [← mul_assoc, div_mul_eq_mul_div, mul_div_assoc, mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (cellFraction_mem k ht).2.le

theorem fractionalInnovation_tendsto (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∀ n, MemLp (fractionalInnovation S (K n) t f) 2 (runLaw M (K n))) ∧
      Tendsto (fun n => lpNorm (fractionalInnovation S (K n) t f) 2
        (runLaw M (K n))) atTop (𝓝 0) := by
  have h n := fractionalInnovation_bound S (K n) ht hf hb
  refine ⟨fun n => (h n).1, squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (h n).2) ?_⟩
  simpa using hp.sqrt.mul_const (2*B)

/-- The record displacement also contains its fractional drift.
Its coefficient is bounded by the fraction of labels replaced. -/
theorem record_sub_polygon_bound (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0))
    (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n t, t ∈ Icc 0 H →
      ∀ {f : Point d → ℝ}, Measurable f → ∀ {B : ℝ}, (∀ x, |f x| ≤ B) →
        let E := fun ω => centeredRecord S (K n) ω (completed (K n) t) f - polygon S (K n) ω t f
        MemLp E 2 (runLaw M (K n)) ∧ lpNorm E 2 (runLaw M (K n)) ≤
          Real.sqrt (fraction (K n)) * (2*B) + fraction (K n) * (L*B) := by
  obtain ⟨L,hL,hD⟩ := drift_moment S K hp hrev hH
  refine ⟨L,hL,?_⟩
  intro n t ht f hf B hb E
  let k := K n
  let α := cellFraction k t * fraction k
  let D (ω : Noise M k) := predictiveDrift S k ω (completed k t) f
  have he : E = -(fractionalInnovation S k t f + α • D) := by
    funext ω
    change centeredRecord S k ω (completed k t) f - polygon S k ω t f = _
    rw [polygon, centeredRecord_increment, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, fractionalInnovation]
    unfold α D
    ring
  obtain ⟨hi,bi⟩ := fractionalInnovation_bound S k ht.1 hf hb
  obtain ⟨hd,bd⟩ := hD n _ ((time_completed_le k ht.1).trans ht.2) hf hb
  rw [he]
  refine ⟨(hi.add (hd.const_smul _)).neg, ?_⟩
  rw [lpNorm_neg]
  apply (lpNorm_add_le hi (by norm_num)).trans
  have ha : 0 ≤ α := mul_nonneg (cellFraction_mem k ht.1).1 (fraction_pos k).le
  rw [lpNorm_const_smul, Real.nnnorm_of_nonneg ha]
  exact add_le_add bi (mul_le_mul
    (mul_le_of_le_one_left (fraction_pos k).le (cellFraction_mem k ht.1).2.le)
    bd lpNorm_nonneg (fraction_pos k).le)

end ParticleReview.Growing.Wide
