module

public import ParticleGrowingProjection
public import ParticleGrowingBracket
public import ParticleBatchDrivingArray

/-! # Stable Gaussian limit for joint projections of the birth innovations

In G2T.19–21 each of the K children is revealed separately. All children
in a completed batch use the same deterministic test. The L¹ estimate
below applies even at the jumps where a coordinate stops. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling EvidenceBounds
namespace ParticleReview.Growing
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M) (hrev : S.Reversible)
  (K : ∀ n, Width n) (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) {H : ℝ}
include hrev hp

theorem chronological_variance_error (hH : 0 ≤ H)
    (F : ℕ → ℕ → Point d → ℝ) (hm : ∀ n j, Measurable (F n j))
    {B : ℝ} (hb : ∀ n j x, |F n j x| ≤ B) :
    let Y n q := childInnovation S (K n) q (F n (batchIndex (K n) q))
    let v n j := testCov (fluidLiveMean M (projIcc 0 H hH (time (K n) (j+1)))) (F n j) (F n j)
    Tendsto (fun n => (∑ q ∈ Finset.range (completed (K n) H * width (K n)), ∫ ω,
      |(runLaw M (K n))[Y n q * Y n q | childFiltration M (K n) q] ω -
        v n (batchIndex (K n) q)| ∂runLaw M (K n)) / population n) atTop (𝓝 0) := by
  intro Y v
  obtain ⟨C,hC,he⟩ := event_covariance_error S hrev hH
  have hB := (abs_nonneg _).trans (hb 0 0 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => H * (C*B*B / Real.sqrt (population n))) atTop (𝓝 0) by
      simpa using ((Real.tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop (C*B*B)).const_mul H)
  · exact Eventually.of_forall fun n => div_nonneg
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
      (by unfold population; positivity)
  filter_upwards [hp.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n hk
  have hn : 0 < population n := by unfold population; positivity
  rw [div_le_iff₀ hn]
  refine le_trans (b := ∑ _q ∈ Finset.range (completed (K n) H * width (K n)),
    C*B*B / Real.sqrt (population n)) (Finset.sum_le_sum fun q hq => ?_) ?_
  · let j := batchIndex (K n) q
    have hj : j < completed (K n) H :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (Finset.mem_range.mp hq)
    have ht := time_succ_le_of_lt_completed (K n) hj
    have hu : (projIcc 0 H hH (time (K n) (j+1)) : ℝ) = time (K n) (j+1) :=
      congrArg Subtype.val (projIcc_of_mem hH ⟨time_nonneg _ _,ht⟩)
    have hbb : BB (F n j) := ⟨hm n j,B,hb n j⟩
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      (he (K n) hk j ht (hm n j) (hm n j) (hb n j) (hb n j))
    filter_upwards [condExp_childInnovation_cov S (K n) q hbb hbb] with ω hw
    unfold Y v
    dsimp only [j] at hw hu
    rw [hw, hu]
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (completed_mul_width_le (K n) hH)
      (show 0 ≤ C*B*B / Real.sqrt (population n) by positivity)).trans_eq (by ring)

set_option maxHeartbeats 600000 in
theorem finiteEventBirth_projection (hH : 0 ≤ H)
    (t : Fin m → ClockInterval H) (f : Fin m → ℝ → Point d → ℝ)
    (hf : ∀ i s, s ∈ Icc 0 H → Measurable (f i s))
    {B : ℝ} (hb : ∀ i s, s ∈ Icc 0 H → ∀ x, |f i s x| ≤ B)
    (uf : ∀ i, UniformTimeTest H (f i)) (a : Fin m → ℝ)
    (A : ∀ n, Noise M (K n) → ℂ)
    (hA : ∀ n, Measurable[historyFiltration M (K n) 0] (A n)) (bA : ∀ n ω, ‖A n ω‖ ≤ 1)
    (u : ℝ) :
    let X n j i := batchInnovation S (K n) j (f i (time (K n) (j+1)))
    0 ≤ finiteBirthVariance M t f a ∧
    Tendsto (fun n => (∫ ω, A n ω * Complex.exp (((u/Real.sqrt (population n)) *
      ∑ i, a i * ∑ j ∈ Finset.range (completed (K n) (t i)), X n j i ω : ℝ) * Complex.I)
        ∂runLaw M (K n)) - (∫ ω, A n ω ∂runLaw M (K n)) *
          (Real.exp (-(u^2/2) * finiteBirthVariance M t f a) : ℂ)) atTop (𝓝 0) := by
  intro X
  let L n := completed (K n) H * width (K n)
  let F n := projectionTest (K n) hH t f a
  let J n q := batchIndex (K n) q
  let Y n q := childInnovation S (K n) q (F n (J n q))
  let v n q := projectionVariance M (K n) hH t f a (J n q)
  have hm n j := measurable_projectionTest (K n) hH t f hf a j
  have hbF n j := abs_projectionTest_le (K n) hH t f hb a j
  have hv n q := projectionVariance_bounds M (K n) hH t f hf hb a (J n q)
  have hN n : 0 < population n := by unfold population; positivity
  have hL n : (L n : ℝ) ≤ H * population n := by
    unfold L
    rw [mul_comm H, Nat.cast_mul]
    exact completed_mul_width_le (K n) hH
  have h0 n : Measurable[childFiltration M (K n) 0] (A n) := by
    have he := childFiltration_first M (K n) 0
    rw [Nat.zero_mul] at he
    rw [he]
    exact hA n
  have hvSum : Tendsto (fun n => (∑ q ∈ Finset.range (L n), v n q) / population n)
      atTop (𝓝 (finiteBirthVariance M t f a)) :=
    chronologicalVariance_limit M K hp hH t f hf hb uf a
  refine ⟨ge_of_tendsto hvSum (Eventually.of_forall fun n =>
    div_nonneg (Finset.sum_nonneg fun q _ => (hv n q).1) (hN n).le), ?_⟩
  have h := Batch.array_charFun_gaussian_limit
    (Ω := fun n => Noise M (K n)) (mΩ := fun n => inferInstanceAs (MeasurableSpace (Noise M (K n))))
    (fun n => runLaw M (K n)) (fun n => childFiltration M (K n)) population hN
    population_tendsto L hL A h0 bA Y
    (fun n q => measurable_childInnovation_succ S (K n) q (hm n (J n q)))
    (fun n q => abs_childInnovation_le S (K n) q (hbF n (J n q)))
    (fun n q => condExp_childInnovation S (K n) q ⟨hm n (J n q),_,hbF n (J n q)⟩)
    v (fun n q => (hv n q).1) (fun n q => (hv n q).2) hvSum
    (chronological_variance_error S hrev K hp hH F hm hbF) u
  refine h.congr fun n => ?_
  simp only [X,Y,F,J,L,chronological_projection S _ hH t f hf hb a]

end ParticleReview.Growing
