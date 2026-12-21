module

public import ParticleHitExpansion
public import ParticleHitScale
public import ParticleCoordinates

/-! # Uniform comparison for strict threshold reports under reversible schedules -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Unit-envelope version. The supremum is taken before its second moment,
and each row is integrable even before the modulus estimates become effective. -/
theorem hitComparison_unit (hrev : S.Reversible) (B H : ℝ) (hB : 0 ≤ B) (hH : B < H)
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
  obtain ⟨K,hK,hY⟩ := hitControl_moments S hrev hB hH hf bf
  have hH' := hB.trans hH.le
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le lpNorm_nonneg, ?_⟩
  intro ε hε
  have hq : 0 < ε / 3 := by positivity
  obtain ⟨δ,hδ,hfδ,h1δ⟩ := (eventually_mem_nhdsWithin.and
    ((hitModulus_lpNorm S hrev hH' hf bf hq).and
      (hitModulus_lpNorm S hrev hH' measurable_const (fun _ => abs_one.le) hq))).exists
  have hδ' : 0 < δ := hδ
  let c := fun n => (14+4/δ)/Real.sqrt (population n)
  have hc : Tendsto (fun n => c n * (K*K)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop
      (14+4/δ)).mul_const (K*K)
  filter_upwards [hfδ,h1δ,hc.eventually_lt_const hq] with n hx hz hc'
  obtain ⟨Y,hY,hYn,hy⟩ := hY n
  let A := hitModulus S H f δ n
  let Z := hitModulus S H (fun _ => 1) δ n
  have h2 := lpNorm_mul_four_four_le hY hY
  have hsum := (hx.1.add hz.1).add (h2.1.const_smul (c n))
  have hdom (ω) : ‖X n ω‖ ≤ (A + Z + c n • (Y*Y)) ω := by
    rw [Real.norm_of_nonneg (hn n ω)]
    exact ciSup_le fun b : ClockInterval B => hitError_bound S hH.le b.2 hf bf
      (hy ω).1 (hy ω).2 hδ' i
  have hc0 : 0 ≤ c n := by dsimp [c]; positivity
  apply lt_of_le_of_lt (lpNorm_mono_real hsum hdom)
  apply lt_of_le_of_lt (lpNorm_add_le (hx.1.add hz.1) (by norm_num))
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc0]
  have hnorm := (lpNorm_add_le (g := Z) hx.1 (by norm_num)).trans (add_le_add hx.2 hz.2)
  have hlast := (mul_le_mul_of_nonneg_left (h2.2.trans
    (mul_le_mul hYn hYn lpNorm_nonneg hK)) hc0).trans_lt hc'
  exact (add_lt_add_of_le_of_lt hnorm hlast).trans_eq (by ring)

/-- The uniform random-time comparison used in A1 and A2. The external levels
range over [0,B] with B strictly less than the search horizon. -/
theorem hitComparison : HitComparison S :=
  hitComparison_of_unit S (hitComparison_unit S)

end ParticleReview
