module

public import ParticleAdaptiveHitExpansion
public import ParticleHitScale
public import ParticleAdaptiveHitCoordinates

/-! # Uniform comparison for strict threshold reports on clipped and oracle rows -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- Unit-envelope version. The supremum is taken before its second moment,
and each row is integrable even before the modulus estimates become effective. -/
theorem hitComparison_unit (κ : ℝ) {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hA : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    (B H : ℝ) (hB : 0 ≤ B) (hH : B < H)
    (f : Point d → ℝ) (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (i : Fin 4) :
    UniformRowL2 M B (hitError S H f i) := by
  let : Nonempty (ClockInterval B) := ⟨⟨0,le_rfl,hB⟩⟩
  let X (n : ℕ) := supError B (hitError S H f i n)
  let R (n : ℕ) := Real.sqrt (population n)*(H+2) + 2*(2*Real.sqrt (population n)*(1+H)*1)
  have hd (n : ℕ) (ω : Noise M.toSamplerData n) (b : ℝ) (hb : b ∈ Icc 0 B) :
      |hitError S H f i n ω b| ≤ R n := hitError_row_bound S hH.le hb hf bf i n ω
  have hm (n : ℕ) : Measurable (X n) :=
    measurable_supError_of_right hB (fun b _ => measurable_hitError S H b hf i n)
      (fun ω _ hb => continuousWithinAt_hitError S H hb.1 hf bf i n ω)
      (fun ω => ⟨R n,hd n ω⟩)
  have hn (n : ℕ) (ω) : 0 ≤ X n ω := Real.iSup_nonneg fun _ => abs_nonneg _
  refine ⟨fun n ω => ⟨R n, forall_mem_range.mpr fun b => hd n ω b b.2⟩, ?_, ?_⟩
  · intro n
    exact MemLp.of_bound (hm n).aestronglyMeasurable (R n) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hn n ω)]
      exact ciSup_le fun b : ClockInterval B => hd n ω b b.2)
  obtain ⟨K,hK,hY⟩ := hitControl_moments S κ hc hcC hA hB hH hf bf
  have hH' := hB.trans hH.le
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le lpNorm_nonneg, ?_⟩
  intro ε hε
  have hq : 0 < ε / 3 := by positivity
  obtain ⟨δ,hδ,hfδ,h1δ⟩ := (eventually_mem_nhdsWithin.and
    ((hitModulus_lpNorm S κ hc hcC hA hH' hf bf hq).and
      (hitModulus_lpNorm S κ hc hcC hA hH' measurable_const (fun _ => abs_one.le) hq))).exists
  have hδ' : 0 < δ := hδ
  let coeff := fun n => (14+4/δ)/Real.sqrt (population n)
  have hcoeff : Tendsto (fun n => coeff n * (K*K)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop
      (14+4/δ)).mul_const (K*K)
  filter_upwards [hfδ,h1δ,hcoeff.eventually_lt_const hq] with n hx hz hc'
  obtain ⟨Y,hY,hYn,hy⟩ := hY n
  let W := clippedFamily M hc hcC hH'
  let A := hitModulus S W H f δ n
  let Z := hitModulus S W H (fun _ => 1) δ n
  have h2 := lpNorm_mul_four_four_le hY hY
  have hsum := (hx.1.add hz.1).add (h2.1.const_smul (coeff n))
  have hdom (ω) : ‖X n ω‖ ≤ (A + Z + coeff n • (Y*Y)) ω := by
    rw [Real.norm_of_nonneg (hn n ω)]
    exact ciSup_le fun b : ClockInterval B => hitError_bound S W hH.le b.2 hf bf
      (hy ω).1 (hy ω).2 hδ' i
  have hc0 : 0 ≤ coeff n := by dsimp [coeff]; positivity
  apply lt_of_le_of_lt (lpNorm_mono_real hsum hdom)
  apply lt_of_le_of_lt (lpNorm_add_le (hx.1.add hz.1) (by norm_num))
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc0]
  have hnorm := (lpNorm_add_le (g := Z) hx.1 (by norm_num)).trans (add_le_add hx.2 hz.2)
  have hlast := (mul_le_mul_of_nonneg_left (h2.2.trans
    (mul_le_mul hYn hYn lpNorm_nonneg hK)) hc0).trans_lt hc'
  exact (add_lt_add_of_le_of_lt hnorm hlast).trans_eq (by ring)

theorem hitError_const_mul (H : ℝ) (f : Point d → ℝ) (i : Fin 4) (c : ℝ) :
    hitError S H (fun x => c * f x) i =
      fun n ω b => (if i = 0 ∨ i = 1 then 1 else c) * hitError S H f i n ω b := by
  funext n ω b
  have hcut : cutTest M (r b) (fun x => c * f x) =
      fun x => c * cutTest M (r b) f x := by
    funext x
    by_cases h : M.mass x < r b <;> simp [cutTest,h]
  have hm : fluidLiveMean M b (fun x => c * f x) = c * fluidLiveMean M b f := by
    rw [fluidLiveMean, hcut, integral_const_mul, fluidLiveMean, mul_div_assoc]
  have hl (j : ℕ) : S.liveMean n ω j (fun x => c * f x) = c * S.liveMean n ω j f := by
    rw [AdaptiveRule.liveMean, ← Finset.mul_sum, AdaptiveRule.liveMean, mul_div_assoc]
  simp only [hitError, hm, hl, hcut, S.centeredRecord_mul]
  by_cases h0 : i = 0
  · simp [h0]
  by_cases h1 : i = 1
  · simp [h1]
  simp only [h0, h1, false_or, ite_false]
  split <;> ring

/-- The uniform random-time comparison used in A1 and A2. The external levels
range over [0,B] with B strictly less than the search horizon. -/
theorem hitComparison (κ : ℝ) {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hA : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    {B H : ℝ} (hB : 0 ≤ B) (hBH : B < H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ D : ℝ, ∀ x, |f x| ≤ D) (i : Fin 4) :
    UniformRowL2 M B (hitError S H f i) := by
  obtain ⟨D,hD⟩ := bf
  have hD0 := (abs_nonneg _).trans (hD 0)
  have hc' : 0 < D + 1 := by positivity
  let g := fun x => f x / (D+1)
  have hg : Measurable g := hf.div_const _
  have bg (x) : |g x| ≤ 1 := by
    unfold g
    rw [abs_div, abs_of_pos hc', div_le_one hc']
    exact (hD _).trans (le_add_of_nonneg_right zero_le_one)
  have he : f = fun x => (D+1) * g x := funext fun _ => (mul_div_cancel₀ _ hc'.ne').symm
  rw [he, hitError_const_mul]
  exact (hitComparison_unit S κ hc hcC hA B H hB hBH g hg bg i).const_mul_pos hB (by split <;> positivity)

end ParticleReview.AdaptiveRule
