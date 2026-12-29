module

public import ParticleBatchDrivingDefs
public import ParticleBatchDrivingArray
public import ParticleBatchBracketLimit
public import BirthFiniteCLT
import all DirectBirthBracket
import all BirthFiniteVariance

/-! # Joint birth projections at several terminal times

G2T.19–21. A scalar projection keeps exactly the tests still active at
each right endpoint. We use the cellwise L¹ estimate of the paired
bracket, which allows the test to jump when a coordinate stops. Each
pair of coordinates then has its own quadrature through the earlier
endpoint. The multiplier may include the entire initial cloud. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling EvidenceBounds
namespace ParticleReview.Batch
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem innovation_linearCombination (n k : ℕ) (a : Fin m → ℝ)
    (f : Fin m → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) (ω : Noise M n) :
    innovation S n k (fun x => ∑ i, a i * f i x) ω =
      ∑ i, a i * innovation S n k (f i) ω := by
  let X := live S n ω k
  let o := (ω.2 k).1
  let μ := childLaw S X o
  choose B hB using hb
  have hm : Measurable (fun x => ∑ i, a i * f i x) :=
    Finset.measurable_sum _ fun i _ => (hf i).const_mul _
  have hsum (x) : |∑ i, a i * f i x| ≤ ∑ i, |a i| * B i := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    exact Finset.sum_le_sum fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hB i x) (abs_nonneg _))
  have hi i : Integrable (f i) μ :=
    .of_bound (hf i).aestronglyMeasurable (B i) (ae_of_all _ (hB i))
  have he i := integral_childLaw S X o (show BB (f i) from ⟨hf i,B i,hB i⟩)
  unfold innovation
  rw [← integral_childLaw S X o (show BB (fun x => ∑ i, a i * f i x) from ⟨hm,_,hsum⟩),
    integral_finsetSum _ (fun i _ => (hi i).const_mul (a i))]
  simp only [integral_const_mul, μ, he, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_left_comm ..

variable {H : ℝ} (hrev : S.Reversible)
include hrev

/-- Per-event L¹ control before summing allows the active set to change. -/
theorem array_variance_error (hH : 0 ≤ H) (f : ℕ → ℕ → Point d → ℝ)
    (hf : ∀ n k, Measurable (f n k)) {B : ℝ} (bf : ∀ n k x, |f n k x| ≤ B) :
    let Y n k := innovation S n k (f n k)
    Tendsto (fun n => (∑ k ∈ Finset.range (completed n H), ∫ ω,
      |(runLaw M n)[Y n k * Y n k | historyFiltration M n k] ω -
        2 * testCov (fluidLiveMean M (time n (k+1))) (f n k) (f n k)| ∂runLaw M n)
      / population (n+1)) atTop (𝓝 0) := by
  intro Y
  obtain ⟨C,hC,he⟩ := event_covariance_error S hrev hH
  have hB := (abs_nonneg _).trans (bf 0 0 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => H * (C*B*B / Real.sqrt (population (n+1)))) atTop (𝓝 0) by
      simpa using ((Real.tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop (C*B*B)).const_mul H)
  · exact fun n => div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
      (by unfold population; positivity)
  intro n
  have hn : 0 < population (n+1) := by unfold population; positivity
  rw [div_le_iff₀ hn]
  refine le_trans (b := ∑ _k ∈ Finset.range (completed n H),
    C*B*B / Real.sqrt (population (n+1))) (Finset.sum_le_sum fun k hk => ?_) ?_
  · have ht := time_succ_le_of_lt_completed n (Finset.mem_range.mp hk)
    have hbb : BB (f n k) := ⟨hf n k,B,bf n k⟩
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      (he n k ht (hf n k) (hf n k) (bf n k) (bf n k))
    filter_upwards [condExp_innovation_cov S n k hbb hbb] with ω hw
    exact congrArg (fun y => |y - 2 * testCov (fluidLiveMean M (time n (k+1))) (f n k) (f n k)|) hw
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (completed_le_mul n hH)
      (show 0 ≤ C*B*B / Real.sqrt (population (n+1)) by positivity)).trans_eq (by ring)

/-- Initial-weighted factorization for projected birth sums, including
zero or repeated times and singular limiting covariance. -/
theorem finiteEventBirth_projection (hH : 0 ≤ H)
    (t : Fin m → ClockInterval H) (f : Fin m → ℝ → Point d → ℝ)
    (hf : ∀ i s, s ∈ Icc 0 H → Measurable (f i s))
    {B : ℝ} (hb : ∀ i s, s ∈ Icc 0 H → ∀ x, |f i s x| ≤ B)
    (uf : ∀ i, UniformTimeTest H (f i)) (a : Fin m → ℝ)
    (A : ∀ n, Noise M n → ℂ)
    (hA : ∀ n, Measurable[historyFiltration M n 0] (A n)) (bA : ∀ n ω, ‖A n ω‖ ≤ 1)
    (u : ℝ) :
    let X n k i := innovation S n k (f i (time n (k+1)))
    0 ≤ finiteBirthVariance M t f a ∧
    Tendsto (fun n => (∫ ω, A n ω * Complex.exp (((u/Real.sqrt (population (n+1))) *
      ∑ i, a i * ∑ k ∈ Finset.range (completed n (t i)), X n k i ω : ℝ) * Complex.I) ∂runLaw M n) -
      (∫ ω, A n ω ∂runLaw M n) * (Real.exp (-(u^2/2) * finiteBirthVariance M t f a) : ℂ))
      atTop (𝓝 0) := by
  intro X
  let N n := population (n+1)
  let K n := completed n H
  let s (n k : ℕ) := time n (k+1)
  let q n k := projIcc 0 H hH (s n k)
  let b n k i := if k < completed n (t i) then a i else 0
  let F n k x := ∑ i, b n k i * f i (q n k) x
  let Y n k := innovation S n k (F n k)
  let v n k := testCov (fluidLiveMean M (q n k)) (F n k) (F n k)
  let V n k i j := testCov (fluidLiveMean M (s n k)) (f i (s n k)) (f j (s n k))
  have hN n : 0 < N n := by dsimp [N,population]; positivity
  have hK n : (K n : ℝ) ≤ H * N n := by rw [mul_comm]; exact completed_le_mul n hH
  have he n k (hk : k ∈ Finset.range (K n)) : (q n k : ℝ) = s n k := by
    apply congrArg Subtype.val (projIcc_of_mem hH _)
    exact ⟨time_nonneg n _,time_succ_le_of_lt_completed n (Finset.mem_range.mp hk)⟩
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
  have eY n k (hk : k ∈ Finset.range (K n)) (ω : Noise M n) :
      Y n k ω = ∑ i, b n k i * X n k i ω := by
    have h := innovation_linearCombination S n k (b n k) (fun i => f i (q n k))
      (fun i => hf i _ (q n k).2) (fun i => ⟨B,hb i _ (q n k).2⟩) ω
    simpa only [Y,F,X,he n k hk,s] using h
  have hS : Tendsto (fun n => (∑ k ∈ Finset.range (K n), 2 * v n k) / N n) atTop
      (𝓝 (finiteBirthVariance M t f a)) := by
    let J n i := completed n (t i)
    have hm n := completed_mono n
    have hsum n : (∑ k ∈ Finset.range (K n), 2 * v n k) / N n =
        ∑ i, ∑ j, a i * a j *
          (fraction n * ∑ k ∈ Finset.range (completed n (min (t i : ℝ) (t j))), V n k i j) := by
      rw [← Finset.mul_sum, ← div_mul_eq_mul_div, Finset.sum_congr rfl (fun k hk => eV n k hk),
        sum_masked_prefix (K n) (J n) (fun i => hm n (t i).2.2) a (V n)]
      simp only [(hm n).map_min, J, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => mul_left_comm ..
    simp_rw [hsum]
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    apply Tendsto.const_mul
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [mesh_uniform hH
      (continuousOn_event_covariance M hH (f i) (f j) (hf i) (hf j) (hb i) (hb j) (uf i) (uf j))
      hε] with n hn
    rw [Real.dist_eq]
    exact hn (min (t i : ℝ) (t j)) ⟨le_min (t i).2.1 (t j).2.1, (min_le_left ..).trans (t i).2.2⟩
  have hL : Tendsto (fun n => (∑ k ∈ Finset.range (K n), ∫ ω,
      |(runLaw M n)[Y n k * Y n k | historyFiltration M n k] ω - 2 * v n k| ∂runLaw M n) / N n)
      atTop (𝓝 0) := by
    refine (array_variance_error S hrev hH F hmF hbF).congr (fun n => ?_)
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp only [v, he n k hk, s, Y]
  refine ⟨ge_of_tendsto hS (Eventually.of_forall fun n => div_nonneg
    (Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (hV n k).1) (hN n).le), ?_⟩
  have h := array_charFun_gaussian_limit (mΩ := fun n => inferInstanceAs (MeasurableSpace (Noise M n)))
    (runLaw M) (historyFiltration M) N hN
    population_tendsto K hK A hA bA Y
    (fun n k => measurable_innovation_succ S n k (hmF n k))
    (fun n k => abs_innovation_le S n k (hbF n k))
    (fun n k => condExp_innovation S n k ⟨hmF n k,_,hbF n k⟩)
    (fun n k => 2 * v n k) (fun n k => mul_nonneg (by norm_num) (hV n k).1)
    (fun n k => mul_le_mul_of_nonneg_left (hV n k).2 (by norm_num)) hS hL u
  have ep n (ω : Noise M n) : (∑ k ∈ Finset.range (K n), Y n k ω) =
      ∑ i, a i * ∑ k ∈ Finset.range (completed n (t i)), X n k i ω := by
    rw [Finset.sum_congr rfl (fun k hk => eY n k hk ω), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    let T := Finset.range (completed n (t i))
    have hT : T ⊆ Finset.range (K n) := Finset.range_subset_range.mpr
      (completed_mono n (t i).2.2)
    rw [← Finset.sum_subset hT (fun k _ hk => by
      change (if k < completed n (t i) then a i else 0) * X n k i ω = 0
      simp [show ¬k < completed n (t i) from fun hh => hk (Finset.mem_range.mpr hh)])]
    exact Finset.sum_congr rfl fun k hk => by simp [b,Finset.mem_range.mp hk]
  convert h using 1
  funext n
  congr 2
  funext ω
  simp only [← ep, Y, N]

end ParticleReview.Batch
