module

public import ParticleAdaptiveBracket
public import BirthFiniteCLT
import all DirectBirthBracket
import all BirthFiniteVariance

/-! # Gaussian factorization for adaptive births at several terminal times

At event k+1, project the still-active tests before applying the completed
conditional variance estimate. This permits jumps of the deterministic
coefficients at the terminal times. The scalar variance comparison uses
one deterministic test per event. The Riemann sums are taken separately
for each pair and stop at the earlier of the two terminal times. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M)

theorem birthInnovation_linearCombination (n k : ℕ) (a : Fin m → ℝ)
    (f : Fin m → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) (ω : Noise M.toSamplerData n) :
    S.birthInnovation n k (fun x => ∑ i, a i * f i x) ω =
      ∑ i, a i * S.birthInnovation n k (f i) ω := by
  let μ := S.survivorKernel n k (S.live n ω k, (ω.2 k).1)
  choose B hB using hb
  have hm : Measurable (fun x => ∑ i, a i * f i x) :=
    Finset.measurable_sum _ fun i _ => (hf i).const_mul _
  have hsum (x) : |∑ i, a i * f i x| ≤ ∑ i, |a i| * B i := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    exact Finset.sum_le_sum fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hB i x) (abs_nonneg _))
  have hi i : Integrable (f i) μ :=
    .of_bound (hf i).aestronglyMeasurable (B i) (ae_of_all _ (hB i))
  unfold birthInnovation
  rw [S.predict_eq_integral n k hm hsum ω,
    integral_finsetSum _ (fun i _ => (hi i).const_mul (a i))]
  simp only [mul_sub, Finset.sum_sub_distrib, integral_const_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg (a i * ·)
    (S.predict_eq_integral n k (hf i) (hB i) ω).symm

variable {H C : ℝ} (hdft : S.DriftBound H C)
include hdft

/-- The average absolute conditional variance error tends to zero for
any uniformly bounded deterministic triangular array of tests. -/
theorem array_variance_error (hH : 0 ≤ H) (f : ℕ → ℕ → Point d → ℝ)
    (hf : ∀ n k, Measurable (f n k)) {B : ℝ} (bf : ∀ n k x, |f n k x| ≤ B) :
    let D := M.toSamplerData
    let Y n k := S.birthInnovation n k (f n k)
    Tendsto (fun n => (∑ k ∈ Finset.range (completed n H), ∫ ω,
      |(runLaw D n)[Y n k * Y n k | completedFiltration D n k] ω -
        testCov (fluidLiveMean M (((k:ℝ)+1)/population n)) (f n k) (f n k)| ∂runLaw D n)
      / population n) atTop (𝓝 0) := by
  intro D Y
  have hB := (abs_nonneg _).trans (bf 0 0 0)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hr : Tendsto (RefreshSchedule.eventDriftRate C) atTop (𝓝 0) := by
    unfold RefreshSchedule.eventDriftRate
    simpa only [Function.comp_def,add_zero] using
      (Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp hN)
        |C|).add (Tendsto.const_div_atTop hN 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => H * (3*B*B*RefreshSchedule.eventDriftRate C n)) atTop (𝓝 0) by
      simpa using (hr.const_mul (3*B*B)).const_mul H)
  · exact fun n => div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
      (by unfold population; positivity)
  intro n
  have hn : 0 < population n := by unfold population; positivity
  have hc : (completed n H : ℝ) ≤ population n*H :=
    Nat.floor_le (mul_nonneg hn.le hH)
  have he (k : ℕ) (hk : k ∈ Finset.range (completed n H)) :
      ((k:ℝ)+1)/population n ∈ Icc 0 H := by
    refine ⟨by positivity,(div_le_iff₀ hn).mpr ?_⟩
    rw [mul_comm]
    exact le_trans (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk) :
      (k:ℝ)+1 ≤ completed n H) hc
  rw [div_le_iff₀ hn]
  apply (Finset.sum_le_sum (s := Finset.range (completed n H)) fun k hk =>
    S.completed_event_covariance_error_of_drift hdft n k (he k hk).2
      (hf n k) (hf n k) (bf n k) (bf n k)).trans
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (show 0 ≤ 3*B*B*RefreshSchedule.eventDriftRate C n by
    unfold RefreshSchedule.eventDriftRate; positivity)).trans_eq (by ring)

/-- Initial-weighted factorization for projected birth sums, including
zero or repeated times and singular limiting covariance. -/
theorem finiteEventBirth_projection (hH : 0 ≤ H)
    (t : Fin m → ClockInterval H) (f : Fin m → ℝ → Point d → ℝ)
    (hf : ∀ i s, s ∈ Icc 0 H → Measurable (f i s))
    {B : ℝ} (hb : ∀ i s, s ∈ Icc 0 H → ∀ x, |f i s x| ≤ B)
    (uf : ∀ i, UniformTimeTest H (f i)) (a : Fin m → ℝ)
    (A : ∀ n, Noise M.toSamplerData n → ℂ)
    (hA : ∀ n, Measurable[completedFiltration M.toSamplerData n 0] (A n)) (bA : ∀ n ω, ‖A n ω‖ ≤ 1)
    (u : ℝ) :
    let D := M.toSamplerData
    let X n k i := S.birthInnovation n k (f i (((k+1 : ℕ) : ℝ) / population n))
    0 ≤ finiteBirthVariance M t f a ∧
    Tendsto (fun n => (∫ ω, A n ω * Complex.exp (((u/Real.sqrt (population n)) *
      ∑ i, a i * ∑ k ∈ Finset.range (completed n (t i)), X n k i ω : ℝ) * Complex.I) ∂runLaw D n) -
      (∫ ω, A n ω ∂runLaw D n) * (Real.exp (-(u^2/2) * finiteBirthVariance M t f a) : ℂ))
      atTop (𝓝 0) := by
  intro D X
  let N := population
  let K n := completed n H
  let s (n k : ℕ) := ((k+1 : ℕ) : ℝ) / N n
  let q n k := projIcc 0 H hH (s n k)
  let b n k i := if k < completed n (t i) then a i else 0
  let F n k x := ∑ i, b n k i * f i (q n k) x
  let Y n k := S.birthInnovation n k (F n k)
  let v n k := testCov (fluidLiveMean M (q n k)) (F n k) (F n k)
  let V n k i j := testCov (fluidLiveMean M (s n k)) (f i (s n k)) (f j (s n k))
  have hN n : 0 < N n := by dsimp [N,population]; positivity
  have hK n : (K n : ℝ) ≤ H * N n := by rw [mul_comm]; exact Nat.floor_le (mul_nonneg (hN n).le hH)
  have he n k (hk : k ∈ Finset.range (K n)) : (q n k : ℝ) = s n k := by
    apply congrArg Subtype.val (projIcc_of_mem hH _)
    refine ⟨div_nonneg (Nat.cast_nonneg _) (hN n).le, (div_le_iff₀ (hN n)).mpr ?_⟩
    exact (show ((k+1 : ℕ) : ℝ) ≤ K n by exact_mod_cast Finset.mem_range.mp hk).trans (hK n)
  have hmF n k : Measurable (F n k) := Finset.measurable_sum _ fun i _ =>
    (hf i _ (q n k).2).const_mul _
  have hbF n k x : |F n k x| ≤ ∑ i, |a i| * |B| := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    apply mul_le_mul _ ((hb i _ (q n k).2 x).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
    dsimp [b]; split <;> simp
  have hV n k : v n k ∈ Icc 0 ((∑ i, |a i| * |B|)^2) :=
    fluidLiveVariance_bounds M hH (q n k) (hmF n k) (hbF n k)
  have eV n k (hk : k ∈ Finset.range (K n)) :
      v n k = ∑ i, ∑ j, b n k i * b n k j * V n k i j := by
    have h := fluidLiveVariance_linearCombination M hH (q n k) (b n k) (fun i => f i (q n k))
      (fun i => hf i _ (q n k).2) (fun i => ⟨B,hb i _ (q n k).2⟩)
    simpa only [v, F, V, he n k hk] using h
  have eY n k (hk : k ∈ Finset.range (K n)) (ω : Noise D n) :
      Y n k ω = ∑ i, b n k i * X n k i ω := by
    have h := S.birthInnovation_linearCombination n k (b n k) (fun i => f i (q n k))
      (fun i => hf i _ (q n k).2) (fun i => ⟨B,hb i _ (q n k).2⟩) ω
    simpa only [Y,F,X,he n k hk,s,N] using h
  have hS : Tendsto (fun n => (∑ k ∈ Finset.range (K n), v n k) / N n) atTop
      (𝓝 (finiteBirthVariance M t f a)) := by
    let J n i := completed n (t i)
    have hm n : Monotone (completed n) :=
      fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (hN n).le)
    have hsum n : (∑ k ∈ Finset.range (K n), v n k) / N n =
        ∑ i, ∑ j, a i * a j *
          ((∑ k ∈ Finset.range (completed n (min (t i : ℝ) (t j))), V n k i j) / N n) := by
      rw [Finset.sum_congr rfl (fun k hk => eV n k hk),
        sum_masked_prefix (K n) (J n) (fun i => hm n (t i).2.2) a (V n)]
      simp only [Finset.sum_div, mul_div_assoc, (hm n).map_min, J]
    simp_rw [hsum]
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    apply Tendsto.const_mul
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_right_sum hH (half_pos hε)
      (continuousOn_event_covariance M hH (f i) (f j) (hf i) (hf j) (hb i) (hb j) (uf i) (uf j))] with n hn
    rw [Real.dist_eq, abs_sub_comm]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    simpa only [V, s, N, Nat.cast_add, Nat.cast_one] using
      hn ⟨min (t i : ℝ) (t j), le_min (t i).2.1 (t j).2.1, (min_le_left ..).trans (t i).2.2⟩
  have hL : Tendsto (fun n => (∑ k ∈ Finset.range (K n), ∫ ω,
      |(runLaw D n)[Y n k * Y n k | completedFiltration D n k] ω - v n k| ∂runLaw D n) / N n)
      atTop (𝓝 0) := by
    refine (S.array_variance_error hdft hH F hmF hbF).congr (fun n => ?_)
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp only [v, he n k hk, s, N, Nat.cast_add, Nat.cast_one, Y, D]
  refine ⟨ge_of_tendsto hS (Eventually.of_forall fun n => div_nonneg
    (Finset.sum_nonneg fun k _ => (hV n k).1) (hN n).le), ?_⟩
  have h := array_charFun_gaussian_limit D K hK A hA bA Y
    (fun n k => S.measurable_birthInnovation_completed n k _ (hmF n k) ⟨_,hbF n k⟩)
    (fun n k => S.abs_birthInnovation_le n k _ (hbF n k))
    (fun n k => S.condExp_birthInnovation_completed n k _ (hmF n k) ⟨_,hbF n k⟩)
    v (fun n k => (hV n k).1)
    (fun n k => (hV n k).2) hS hL u
  have ep n (ω : Noise D n) : (∑ k ∈ Finset.range (K n), Y n k ω) =
      ∑ i, a i * ∑ k ∈ Finset.range (completed n (t i)), X n k i ω := by
    rw [Finset.sum_congr rfl (fun k hk => eY n k hk ω), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    let T := Finset.range (completed n (t i))
    have hT : T ⊆ Finset.range (K n) := Finset.range_subset_range.mpr
      (Nat.floor_mono (mul_le_mul_of_nonneg_left (t i).2.2 (hN n).le))
    rw [← Finset.sum_subset hT (fun k _ hk => by
      change (if k < completed n (t i) then a i else 0) * X n k i ω = 0
      simp [show ¬k < completed n (t i) from fun hh => hk (Finset.mem_range.mpr hh)])]
    exact Finset.sum_congr rfl fun k hk => by simp [b,Finset.mem_range.mp hk]
  convert h using 1
  funext n
  congr 2
  funext ω
  simp only [← ep, Y]

end ParticleReview.AdaptiveRule
