module

public import RecordSpatialBound
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace NestedSampling
variable {d : ℕ}

/-- Cumulative errors of the deletion-history predictions, before division by N. -/
def birthNoiseSum (D : SamplerData d) (n : ℕ) (f : Point d → ℝ) (k : ℕ)
    (ω : Noise D n) : ℝ := ∑ j ∈ Finset.range k, birthInnovation D n j f ω

theorem martingale_birthNoiseSum (D : SamplerData d) (n : ℕ) (f : Point d → ℝ)
    (hf : Measurable f) (hb : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Martingale (birthNoiseSum D n f) (completedFiltration D n) (runLaw D n) := by
  apply martingale_of_condExp_sub_eq_zero_nat
  · intro k
    apply Finset.stronglyMeasurable_fun_sum
    intro j hj
    exact ((measurable_birthInnovation_completed D n j f hf hb).mono
      ((completedFiltration D n).mono (Finset.mem_range.mp hj)) le_rfl).stronglyMeasurable
  · intro k
    exact integrable_finsetSum _ fun j _ => integrable_birthInnovation D n j f hf hb
  · intro k
    simpa only [show birthNoiseSum D n f (k+1) - birthNoiseSum D n f k =
      birthInnovation D n k f from by ext ω; simp [birthNoiseSum, Finset.sum_range_succ]]
      using condExp_birthInnovation_completed D n k f hf hb

/-- Doob's inequality with the physical birth variance bound. -/
theorem birthNoiseSum_max_tail (D : SamplerData d) (n K : ℕ) (f : Point d → ℝ)
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (a : ℝ≥0) :
    (a : ℝ≥0∞) * runLaw D n {ω | ∃ k ≤ K, (a : ℝ) ≤ (birthNoiseSum D n f k ω)^2} ≤
      ENNReal.ofReal (K * B^2) := by
  let S := birthNoiseSum D n f
  let μ := runLaw D n
  let F := completedFiltration D n
  have hm : Martingale S F μ := martingale_birthNoiseSum D n f hf ⟨B,hb⟩
  have hL (k) : MemLp (S k) 2 μ := by
    apply memLp_finsetSum
    intro j _
    apply MemLp.of_bound (integrable_birthInnovation D n j f hf ⟨B,hb⟩).aestronglyMeasurable (2*B)
    exact ae_of_all _ (abs_birthInnovation_le D n j f hb)
  have hsub : Submartingale (fun k ω => (S k ω)^2) F μ := by
    apply submartingale_nat (fun k => (hm.stronglyAdapted k).pow _) (fun k => (hL k).integrable_sq)
    intro k
    have hi : Integrable (fun ω => ‖S (k+1) ω‖ ^ (2 : ℝ)) μ := by
      simpa [Real.norm_eq_abs] using (hL (k+1)).integrable_sq
    have hj := Integrable.norm_condExp_rpow_le (m := F k) (by norm_num : (1:ℝ) ≤ 2) hi
    filter_upwards [hj, hm.condExp_ae_eq (Nat.le_succ k)] with ω hω hω'
    change S k ω ^ 2 ≤ μ[fun x => S (k+1) x ^ 2 | F k] ω
    simpa [hω', Real.norm_eq_abs] using hω
  let A := {ω | (a : ℝ) ≤ (Finset.range (K+1)).sup' Finset.nonempty_range_add_one
      fun k => (S k ω)^2}
  have hA : {ω | ∃ k ≤ K, (a : ℝ) ≤ (birthNoiseSum D n f k ω)^2} = A := by
    ext ω
    simp [A, Finset.le_sup'_iff, S]
  rw [hA]
  exact (maximal_ineq hsub (fun k ω => sq_nonneg _) K).trans (ENNReal.ofReal_le_ofReal
    ((setIntegral_le_integral (hL K).integrable_sq (ae_of_all μ fun ω => sq_nonneg _)).trans
      (integral_birthInnovation_sum_sq_le D n K (fun _ => f) (fun _ => hf) (fun _ => hb))))


/-- Linear interpolation of the cumulative birth innovations on the physical time grid. -/
def birthNoiseAt (D : SamplerData d) (n : ℕ) (f : Point d → ℝ) (t : ℝ) (ω : Noise D n) : ℝ :=
  (birthNoiseSum D n f (completed n t) ω +
    (population n * t - completed n t) * birthInnovation D n (completed n t) f ω) / population n

theorem birthNoiseAt_uniform_tail (D : SamplerData d) (H : ℝ) (hH : 0 ≤ H)
    (f : Point d → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => runLaw D n {ω | ∃ t ∈ Icc 0 H, δ ≤ |birthNoiseAt D n f t ω|})
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ((H+1) * B^2 / δ^2) / population n) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop) _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim) (fun _ => bot_le)
  intro n
  let N := population n
  let K := completed n H + 1
  let S := birthNoiseSum D n f
  let μ := runLaw D n
  have hN : 0 < N := by dsimp [N, population]; positivity
  have hN1 : 1 ≤ N := by dsimp [N, population]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk : (K : ℝ) ≤ N*(H+1) := by
    have hh := Nat.floor_le (mul_nonneg hN.le hH)
    dsimp [K, completed, N] at *
    push_cast
    linarith
  let A := {ω | ∃ k ≤ K, (δ*N)^2 ≤ (S k ω)^2}
  have hsub : {ω | ∃ t ∈ Icc 0 H, δ ≤ |birthNoiseAt D n f t ω|} ⊆ A := by
    rintro ω ⟨t,ht,htail⟩
    by_contra! h
    change ¬ (∃ k ≤ K, (δ*N)^2 ≤ (S k ω)^2) at h
    push Not at h
    let k := completed n t
    let θ := N*t-k
    have hk' : k ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 hN.le)
    have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht.1))
    have hθ' : θ ≤ 1 := by
      have := Nat.lt_floor_add_one (N*t)
      dsimp [θ,k,N,completed] at *
      linarith
    have hs (j) (hj : j ≤ K) : |S j ω| < δ*N := by
      have hsq := h j hj
      rw [sq_lt_sq, abs_of_pos (mul_pos hδ hN)] at hsq
      exact hsq
    have hl := hs k (hk'.trans (Nat.le_succ _))
    have hr := hs (k+1) (Nat.succ_le_succ hk')
    have he : birthNoiseAt D n f t ω = ((1-θ)*S k ω + θ*S (k+1) ω)/N := by
      simp only [birthNoiseAt, S, birthNoiseSum, Finset.sum_range_succ]
      dsimp [θ,k,N]
      ring
    rw [he,abs_div,abs_of_pos hN,le_div_iff₀ hN] at htail
    have hu := (abs_add_le ((1-θ)*S k ω) (θ*S (k+1) ω))
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hθ'),abs_of_nonneg hθ] at hu
    have hu' := add_le_add (mul_le_mul_of_nonneg_left (le_max_left |S k ω| |S (k+1) ω|)
      (sub_nonneg.mpr hθ')) (mul_le_mul_of_nonneg_left (le_max_right |S k ω| |S (k+1) ω|) hθ)
    nlinarith only [hu, hu', htail, max_lt hl hr]
  let a : ℝ≥0 := ⟨(δ*N)^2,sq_nonneg _⟩
  have hbound := birthNoiseSum_max_tail D n K f hf hb a
  have hreal := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hbound
  have hn : 0 ≤ (K : ℝ)*B^2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  change _ ≤ ENNReal.ofReal _
  apply (measure_mono hsub).trans
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  apply ENNReal.ofReal_le_ofReal
  change ((a : ℝ≥0∞) * μ A).toReal ≤ (ENNReal.ofReal ((K:ℝ)*B^2)).toReal at hreal
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hn] at hreal
  change (δ*N)^2 * (μ A).toReal ≤ K*B^2 at hreal
  apply (le_div_iff₀ hN).mpr
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
  apply (mul_le_mul_iff_left₀ hN).mp
  linarith only [hreal.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg B))]


/-- Integral of an event-indexed step function through a possibly incomplete cell. -/
theorem integral_completed_step (n : ℕ) (p : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, p (completed n s)) =
      ((∑ j ∈ Finset.range (completed n t), p j) +
        (population n*t - completed n t) * p (completed n t)) / population n := by
  let N := population n
  let a (k : ℕ) := (k:ℝ)/N
  let F (s : ℝ) := p (completed n s)
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hmono (j : ℕ) : a j ≤ a (j+1) := by dsimp [a]; gcongr; omega
  have hcell (j : ℕ) {b : ℝ} (hl : a j ≤ b) (hr : b ≤ a (j+1)) :
      IntervalIntegrable F volume (a j) b ∧
      (∫ s in a j..b, F s) = (b-a j)*p j := by
    have he : (Ioo (a j) b).EqOn F (fun _ => p j) := by
      intro s hs
      apply congrArg p
      have h₁ := (div_lt_iff₀ hN).mp hs.1
      have h₂ := (lt_div_iff₀ hN).mp (hs.2.trans_le hr)
      rw [mul_comm s N] at h₁ h₂
      exact (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans h₁.le)).mpr ⟨h₁.le, by simpa using h₂⟩
    constructor
    · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mpr
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mp
        (intervalIntegrable_const (μ := volume) (c := p j))).congr_fun he.symm measurableSet_Ioo
    · rw [intervalIntegral.integral_congr_Ioo_of_le hl he, intervalIntegral.integral_const,
        smul_eq_mul]
  let k := completed n t
  have hl : a k ≤ t := (div_le_iff₀ hN).mpr (by simpa [k,completed,N,mul_comm] using Nat.floor_le (mul_nonneg hN.le ht))
  have hr : t ≤ a (k+1) := (le_div_iff₀ hN).mpr (by simpa [k,completed,N,mul_comm] using (Nat.lt_floor_add_one (N*t)).le)
  have hfull (j : ℕ) := hcell j (hmono j) le_rfl
  have hi := IntervalIntegrable.trans_iterate (n := k) (fun j _ => (hfull j).1)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := k) (fun j _ => (hfull j).1)
  change (∫ s in 0..t, F s) = _
  rw [show (0:ℝ) = a 0 by simp [a], ← intervalIntegral.integral_add_adjacent_intervals hi
    (hcell k hl hr).1, ← hsum, (hcell k hl hr).2]
  simp_rw [(hfull _).2]
  have hw (j : ℕ) : a (j+1)-a j = N⁻¹ := by dsimp [a]; push_cast; ring
  simp_rw [hw, ← Finset.mul_sum]
  change _ = ((∑ j ∈ Finset.range k, p j) + (N*t-k)*p k)/N
  dsimp [a]
  field_simp

/-- Exact martingale balance against the actual deletion-history survivor predictions. -/
theorem recordAt_sub_survivorIntegral (M : Model d) (n : ℕ) (f : Point d → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ω : Noise M.toSamplerData n) :
    recordAt M n ω t f - recordAt M n ω 0 f -
      (∫ s in (0:ℝ)..t, survivorBirthMean M.toSamplerData (live M.toSamplerData n ω (completed n s))
        (ω.2 (completed n s)).1 f) = birthNoiseAt M.toSamplerData n f t ω := by
  let p j := survivorBirthMean M.toSamplerData (live M.toSamplerData n ω j) (ω.2 j).1 f
  rw [integral_completed_step n p ht]
  have hz : completed n 0 = 0 := by simp [completed]
  simp only [recordAt, hz, mul_zero, Nat.cast_zero, sub_zero, ite_true,
    recordMean, Finset.range_zero, Finset.sum_empty, zero_div, add_zero]
  simp only [birthNoiseAt, birthNoiseSum, birthInnovation, Finset.sum_sub_distrib, p]
  split_ifs with h
  · rw [h]
    ring
  · ring

/-- The physical residual against actual predictions vanishes uniformly on compact horizons. -/
theorem recordAt_survivorResidual_uniform_tail (M : Model d) (H : ℝ) (hH : 0 ≤ H)
    (f : Point d → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t ∈ Icc 0 H,
      δ ≤ |recordAt M n ω t f - recordAt M n ω 0 f -
        ∫ s in (0:ℝ)..t, survivorBirthMean M.toSamplerData (live M.toSamplerData n ω (completed n s))
          (ω.2 (completed n s)).1 f|}) atTop (𝓝 0) := by
  convert birthNoiseAt_uniform_tail M.toSamplerData H hH f hf hb hδ using 2 with n
  congr 1
  ext ω
  exact exists_congr fun t => and_congr_right fun ht => by rw [recordAt_sub_survivorIntegral M n f ht.1]

/-- At any fixed observation time the residual converges to zero in probability. -/
theorem recordAt_survivorResidual_tail (M : Model d) {t : ℝ} (ht : 0 ≤ t)
    (f : Point d → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      δ ≤ |recordAt M n ω t f - recordAt M n ω 0 f -
        ∫ s in (0:ℝ)..t, survivorBirthMean M.toSamplerData (live M.toSamplerData n ω (completed n s))
          (ω.2 (completed n s)).1 f|}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (recordAt_survivorResidual_uniform_tail M t ht f hf hb hδ) (fun _ => bot_le)
  exact fun n => measure_mono fun ω hω => ⟨t, ⟨ht,le_rfl⟩, hω⟩

end NestedSampling
