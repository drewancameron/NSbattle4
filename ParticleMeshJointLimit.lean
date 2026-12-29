module

public import ParticleMeshJointArray
public import RefreshDrivingCLT

/-! # Evolving tests against the scheduled driving noise

A centred test remains asymptotically orthogonal to the driving phase if its
summed absolute conditional drift vanishes and its expected variation is
sub-root-population. Centring can include an initial-cloud phase.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Discrete comparison for a triangular array of centred innovations. -/
theorem mesh_char_limit (D : SamplerData d) (K : ℕ → ℕ) {H : ℝ}
    (hK : ∀ n, (K n : ℝ) ≤ H * population n)
    (L : ∀ n, ℕ → Noise D n → ℂ) (hL : ∀ n k, Measurable[completedFiltration D n k] (L n k))
    (bL : ∀ n k ω, ‖L n k ω‖ ≤ 1)
    (hzero : Tendsto (fun n => ∫ ω, L n 0 ω ∂runLaw D n) atTop (𝓝 0))
    (hd : Tendsto (fun n => meshDrift D n (K n) (L n)) atTop (𝓝 0))
    (htv : Tendsto (fun n => meshVariation D n (K n) (L n) / Real.sqrt (population n))
      atTop (𝓝 0))
    (X : ∀ n, ℕ → Noise D n → ℝ)
    (hm : ∀ n k, Measurable[completedFiltration D n (k+1)] (X n k))
    {B : ℝ} (hb : ∀ n k ω, |X n k ω| ≤ B)
    (hz : ∀ n k, (runLaw D n)[X n k | completedFiltration D n k] =ᵐ[runLaw D n] 0)
    (v : ℕ → ℕ → ℝ) {C : ℝ} (hv : ∀ n k, 0 ≤ v n k) (bv : ∀ n k, v n k ≤ C)
    (hvar : Tendsto (fun n => (∑ k ∈ Finset.range (K n), ∫ ω, |(runLaw D n)[
        X n k * X n k | completedFiltration D n k] ω - v n k| ∂runLaw D n) / population n)
        atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun n => ∫ ω, L n (K n) ω * Complex.exp (((u/Real.sqrt (population n)) *
      ∑ k ∈ Finset.range (K n), X n k ω : ℝ) * Complex.I) ∂runLaw D n) atTop (𝓝 0) := by
  let s n := Real.sqrt (population n)
  let t n := u / s n
  let a := u^2/2
  let b := |u| * B
  let Δ n := ∑ k ∈ Finset.range (K n), ∫ ω, |(runLaw D n)[X n k * X n k |
    completedFiltration D n k] ω - v n k| ∂runLaw D n
  have hN n : 0 < population n := by unfold population; positivity
  have hs n : 0 < s n := Real.sqrt_pos.mpr (hN n)
  have hss n : (s n)^2 = population n := Real.sq_sqrt (hN n).le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ht n : (t n)^2/2 = a/population n := by
    dsimp only [t,a]
    rw [div_pow, hss]; ring
  have he n : |t n| * B = b / s n := by
    dsimp [t,b]
    rw [abs_div, abs_of_pos (hs n)]; ring
  have htop : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hroot : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp htop
  have hr : Tendsto (fun n => H * (b^3 / s n * Real.exp (b/s n)) +
      a * (Δ n / population n)) atTop (𝓝 0) := by
    have h₁ := (hroot.const_div_atTop (b^3)).mul (Real.continuous_exp.continuousAt.tendsto.comp
      (hroot.const_div_atTop b))
    simpa using (h₁.const_mul H).add (hvar.const_mul a)
  have hsum := hzero.norm.add ((hd.add (htv.const_mul b)).add hr)
  simp only [norm_zero, mul_zero, add_zero] at hsum
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hsum
  filter_upwards [(htop.const_div_atTop (a*C)).eventually_lt_const zero_lt_one] with n hn
  have h := mesh_char_error D n (K n) (L n) (hL n) (bL n) (X n)
    (hm n) (hb n) (hz n) (t n) (v n) (hv n) (fun k => by
      rw [ht, div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bv n k) ha)
        (hN n).le).trans hn.le)
  refine h.trans ?_
  rw [ht, he, div_mul_eq_mul_div, mul_div_assoc]
  refine add_le_add le_rfl (add_le_add le_rfl (add_le_add ?_ (by unfold Δ; exact le_of_eq (by ring))))
  let := nonempty_of_isProbabilityMeasure (runLaw D 0)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0 0 (Classical.arbitrary _))
  have hb' : 0 ≤ b := mul_nonneg (abs_nonneg _) hB
  have hscale : population n * ((b/s n)^3 * Real.exp (b/s n)) =
      b^3 / s n * Real.exp (b/s n) := by
    rw [← hss n]
    field_simp [(hs n).ne']
  rw [← hscale, ← mul_assoc H]
  exact mul_le_mul_of_nonneg_right (hK n) (by have := hs n; positivity)

variable {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- Any bounded measurable deterministic birth curve, evaluated at completed
right endpoints. In particular this applies to the total evidence curve. -/
theorem mesh_birth_limit (hrev : S.Reversible) (hH : 0 ≤ H)
    (L : ∀ n, ℕ → Noise M.toSamplerData n → ℂ)
    (hL : ∀ n k, Measurable[completedFiltration M.toSamplerData n k] (L n k))
    (bL : ∀ n k ω, ‖L n k ω‖ ≤ 1)
    (hzero : Tendsto (fun n => ∫ ω, L n 0 ω ∂runLaw M.toSamplerData n) atTop (𝓝 0))
    (hd : Tendsto (fun n => meshDrift M.toSamplerData n (completed n H) (L n)) atTop (𝓝 0))
    (htv : Tendsto (fun n => meshVariation M.toSamplerData n (completed n H) (L n) /
      Real.sqrt (population n)) atTop (𝓝 0))
    (f : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    {B : ℝ} (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (u : ℝ) :
    Tendsto (fun n => ∫ ω, L n (completed n H) ω * Complex.exp (((u/Real.sqrt (population n)) *
      ∑ k ∈ Finset.range (completed n H), S.birthInnovation n k
        (f (((k+1 : ℕ) : ℝ)/population n)) ω : ℝ) * Complex.I) ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  let K n := completed n H
  let s (n k : ℕ) := ((k+1 : ℕ) : ℝ) / population n
  let q n k := projIcc 0 H hH (s n k)
  let F n k := f (q n k)
  let Y n k := S.birthInnovation n k (F n k)
  let v n k := testCov (fluidLiveMean M (q n k)) (F n k) (F n k)
  have hN n : 0 < population n := by unfold population; positivity
  have hK n : (K n : ℝ) ≤ H * population n := by
    rw [mul_comm]; exact Nat.floor_le (mul_nonneg (hN n).le hH)
  have he n k (hk : k ∈ Finset.range (K n)) : (q n k : ℝ) = s n k := by
    apply congrArg Subtype.val (projIcc_of_mem hH _)
    refine ⟨div_nonneg (Nat.cast_nonneg _) (hN n).le, (div_le_iff₀ (hN n)).mpr ?_⟩
    exact (show ((k+1 : ℕ) : ℝ) ≤ K n by exact_mod_cast Finset.mem_range.mp hk).trans (hK n)
  have hmF n k : Measurable (F n k) := hf _ (q n k).2
  have hbF n k x : |F n k x| ≤ B := bf _ (q n k).2 x
  have hV n k : v n k ∈ Icc 0 (B^2) :=
    fluidLiveVariance_bounds M hH (q n k) (hmF n k) (hbF n k)
  obtain ⟨_,hdft⟩ := S.driftBound hrev hH
  have hvar : Tendsto (fun n => (∑ k ∈ Finset.range (K n), ∫ ω,
      |(runLaw M.toSamplerData n)[Y n k * Y n k | completedFiltration M.toSamplerData n k] ω -
        v n k| ∂runLaw M.toSamplerData n) / population n) atTop (𝓝 0) := by
    refine (S.array_variance_error hdft hH F hmF hbF).congr (fun n => ?_)
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp only [v, he n k hk, s, Nat.cast_add, Nat.cast_one, Y]
  have h := mesh_char_limit M.toSamplerData K hK L hL bL hzero hd htv Y
    (fun n k => S.measurable_birthInnovation_completed n k _ (hmF n k) ⟨_,hbF n k⟩)
    (fun n k => S.abs_birthInnovation_le n k _ (hbF n k))
    (fun n k => S.condExp_birthInnovation_completed n k _ (hmF n k) ⟨_,hbF n k⟩)
    v (fun n k => (hV n k).1) (fun n k => (hV n k).2) hvar u
  refine h.congr fun n => ?_
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  have hy k (hk : k ∈ Finset.range (K n)) :
      Y n k ω = S.birthInnovation n k (f (s n k)) ω := by simp only [Y, F, he n k hk]
  dsimp only
  rw [Finset.sum_congr rfl hy]

end ParticleReview.Shrinking
