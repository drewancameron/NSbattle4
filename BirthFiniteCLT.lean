module

public import BirthTestCLT
public import BirthLinearCombination
public import BirthFiniteVariance

/-! # Initial-weighted Gaussian projections at distinct terminal times -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace NestedSampling
variable {d m : ℕ}

/-- Covariance quadratic form for the birth contribution of a finite list of
terminal times. Each pair stops at its common time horizon. -/
def finiteBirthVariance (M : Model d) {H : ℝ} (t : Fin m → ClockInterval H)
    (f : Fin m → ℝ → Point d → ℝ) (a : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * a j * ∫ s in 0..min (t i : ℝ) (t j),
    testCov (fluidLiveMean M s) (f i s) (f j s)

private theorem finiteEventBirth_projection (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (t : Fin m → ClockInterval H) (f : Fin m → ℝ → Point d → ℝ)
    (hf : ∀ i s, s ∈ Icc 0 H → Measurable (f i s))
    {B : ℝ} (hb : ∀ i s, s ∈ Icc 0 H → ∀ x, |f i s x| ≤ B)
    (uf : ∀ i, UniformTimeTest H (f i)) (a : Fin m → ℝ)
    (A : ∀ n, Noise M.toSamplerData n → ℂ)
    (hA : ∀ n, Measurable[completedFiltration M.toSamplerData n 0] (A n)) (bA : ∀ n ω, ‖A n ω‖ ≤ 1)
    (u : ℝ) :
    let D := M.toSamplerData
    let X n k i := birthInnovation D n k (f i (((k+1 : ℕ) : ℝ) / population n))
    0 ≤ finiteBirthVariance M t f a ∧
    Tendsto (fun n => (∫ ω, A n ω * Complex.exp (((u/Real.sqrt (population n)) *
      ∑ i, a i * ∑ k ∈ Finset.range (completed n (t i)), X n k i ω : ℝ) * Complex.I) ∂runLaw D n) -
      (∫ ω, A n ω ∂runLaw D n) * (Real.exp (-(u^2/2) * finiteBirthVariance M t f a) : ℂ))
      atTop (𝓝 0) := by
  intro D X
  obtain ⟨hvar, hsum⟩ := finite_event_covariance_limits M hH t a f hf hb uf
  let N := population
  let K n := completed n H
  let s (n k : ℕ) := ((k+1 : ℕ) : ℝ) / N n
  let q n k := projIcc 0 H hH (s n k)
  let b n k i := if k < completed n (t i) then a i else 0
  let F n k x := ∑ i, b n k i * f i (q n k) x
  let Y n k := birthInnovation D n k (F n k)
  let v n k := testCov (fluidLiveMean M (q n k)) (F n k) (F n k)
  let Q n k i j := (runLaw D n)[X n k i * X n k j | completedFiltration D n k]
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
  have eQ n k (hk : k ∈ Finset.range (K n)) :
      (runLaw D n)[Y n k * Y n k | completedFiltration D n k] =ᵐ[runLaw D n]
      fun ω => ∑ i, ∑ j, b n k i * b n k j * Q n k i j ω := by
    have h := condExp_birthInnovation_linearCombination_sq D n k (b n k) (fun i => f i (q n k))
      (fun i => hf i _ (q n k).2) (fun i => ⟨B,hb i _ (q n k).2⟩)
    simpa only [Q,Y,F,X,he n k hk,s,N] using h
  have eY n k (hk : k ∈ Finset.range (K n)) (ω : Noise D n) :
      Y n k ω = ∑ i, b n k i * X n k i ω := by
    have h := birthInnovation_linearCombination D n k (b n k) (fun i => f i (q n k))
      (fun i => hf i _ (q n k).2) (fun i => ⟨B,hb i _ (q n k).2⟩) ω
    simpa only [Y,F,X,he n k hk,s,N] using h
  have hS : Tendsto (fun n => (∑ k ∈ Finset.range (K n), v n k) / N n) atTop
      (𝓝 (finiteBirthVariance M t f a)) := by
    convert hsum using 1
    · funext n; congr 1
      exact Finset.sum_congr rfl fun k hk => eV n k hk
    · simp [finiteBirthVariance]
  have hL : Tendsto (fun n => (∑ k ∈ Finset.range (K n), ∫ ω,
      |(runLaw D n)[Y n k * Y n k | completedFiltration D n k] ω - v n k| ∂runLaw D n) / N n)
      atTop (𝓝 0) := by
    convert hvar using 1
    funext n; congr 1
    apply Finset.sum_congr rfl
    intro k hk
    apply integral_congr_ae
    filter_upwards [eQ n k hk] with ω hω
    rw [hω, eV n k hk]
  refine ⟨ge_of_tendsto hS (Eventually.of_forall fun n => div_nonneg
    (Finset.sum_nonneg fun k _ => (hV n k).1) (hN n).le), ?_⟩
  have h := birth_charFun_gaussian_limit D K hK A hA bA F hmF hbF v (fun n k => (hV n k).1)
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


/-- Each real projection of the finite list of event-time birth sums has the
Gaussian characteristic factor for its pairwise live covariances. Multiplication
by a bounded statistic measurable at the initial cloud preserves the limit. -/
theorem finiteEventBirth_charFun (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (t : Fin m → ClockInterval H) (f : Fin m → ℝ → Point d → ℝ)
    (hf : ∀ i s, s ∈ Icc 0 H → Measurable (f i s))
    {B : ℝ} (hb : ∀ i s, s ∈ Icc 0 H → ∀ x, |f i s x| ≤ B)
    (uf : ∀ i, UniformTimeTest H (f i)) (a : Fin m → ℝ)
    (A : ∀ n, Noise M.toSamplerData n → ℂ)
    (hA : ∀ n, Measurable[completedFiltration M.toSamplerData n 0] (A n)) (bA : ∀ n ω, ‖A n ω‖ ≤ 1)
    (u : ℝ) :
    let D := M.toSamplerData
    let X n k i := birthInnovation D n k (f i (((k+1 : ℕ) : ℝ) / population n))
    Tendsto (fun n => (∫ ω, A n ω * Complex.exp (((u/Real.sqrt (population n)) *
      ∑ i, a i * ∑ k ∈ Finset.range (completed n (t i)), X n k i ω : ℝ) * Complex.I) ∂runLaw D n) -
      (∫ ω, A n ω ∂runLaw D n) * (Real.exp (-(u^2/2) * finiteBirthVariance M t f a) : ℂ))
      atTop (𝓝 0) :=
  (finiteEventBirth_projection M hH t f hf hb uf a A hA bA u).2

/-- The integrated birth cross covariances give a positive semidefinite form,
including lists with coincident times and a zero terminal time. -/
theorem finiteEventBirth_variance_nonneg (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (t : Fin m → ClockInterval H) (f : Fin m → ℝ → Point d → ℝ)
    (hf : ∀ i s, s ∈ Icc 0 H → Measurable (f i s))
    {B : ℝ} (hb : ∀ i s, s ∈ Icc 0 H → ∀ x, |f i s x| ≤ B)
    (uf : ∀ i, UniformTimeTest H (f i)) (a : Fin m → ℝ) :
    0 ≤ finiteBirthVariance M t f a :=
  (finiteEventBirth_projection M hH t f hf hb uf a (fun _ _ => 1)
    (fun _ => measurable_const) (fun _ _ => (norm_one (α := ℂ)).le) 0).1

end NestedSampling
