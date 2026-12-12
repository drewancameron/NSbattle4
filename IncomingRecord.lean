module

public import IncomingInnovation
public import DriftCoordinateMoment

/-! # The incoming record on a short original-clock interval (G3.45) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling
variable {d : ℕ}

/-- The time-zero coordinate is the centered empirical mean of the original N iid live points. -/
theorem centeredRecord_zero_initial (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    centeredRecord M n ω 0 f = sqrt (population n) *
      (liveMean M.toSamplerData n ω 0 f - ∫ x, f x ∂M.prior) := by
  simpa [birthNoiseAt,birthNoiseSum,completed] using centeredRecord_eq_initial_add_noise_add_drift M
    (H := 0) (t := 0) ⟨le_rfl,le_rfl⟩ n ω hf hb

/-- Increment from the actual initial cloud, with both coordinates on the same run. -/
def incomingRecordSup (M : Model d) (n : ℕ) (ε : ℝ) (f : Point d → ℝ) : Noise M.toSamplerData n → ℝ :=
  supError ε (fun ω t => centeredRecord M n ω t f - centeredRecord M n ω 0 f)

/-- Every incoming increment on the closed clock interval is below its path supremum. -/
theorem le_incomingRecordSup (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {ε t : ℝ} (ht : t ∈ Icc 0 ε) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |centeredRecord M n ω t f - centeredRecord M n ω 0 f| ≤ incomingRecordSup M n ε f ω := by
  let F (s : ClockInterval ε) := |centeredRecord M n ω s f - centeredRecord M n ω 0 f|
  have hc : Continuous F := ((continuous_centeredRecord_bounded M n ω (ht.1.trans ht.2) hf hb).sub continuous_const).abs
  exact le_ciSup (f := F) (isCompact_range hc).bddAbove (⟨t,ht⟩ : ClockInterval ε)

theorem measurable_incomingRecordSup (M : Model d) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Measurable (incomingRecordSup M n ε f) := by
  let : Nonempty (ClockInterval ε) := ⟨⟨0,le_rfl,hε⟩⟩
  let X (ω : Noise M.toSamplerData n) (t : ClockInterval ε) :=
    |centeredRecord M n ω t f - centeredRecord M n ω 0 f|
  have hcont (ω) : Continuous (X ω) := ((continuous_centeredRecord_bounded M n ω hε hf hb).sub continuous_const).abs
  have hm (t : ℝ) : Measurable (fun ω => centeredRecord M n ω t f) :=
    measurable_centeredRecord_param M n measurable_id measurable_const (hf.comp measurable_snd)
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq (ClockInterval ε)
  have he (ω) : (⨆ t, X ω t) = ⨆ j, X ω (s j) := by
    have hbd : BddAbove (range (X ω)) := (isCompact_range (hcont ω)).bddAbove
    have hbd' : BddAbove (range (fun j => X ω (s j))) := hbd.mono (range_comp_subset_range s (X ω))
    apply le_antisymm
    · apply ciSup_le
      intro t
      exact hs.induction_on (p := fun t => X ω t ≤ ⨆ j, X ω (s j)) t
        (isClosed_le (hcont ω) continuous_const) (fun j => le_ciSup (f := fun j => X ω (s j)) hbd' j)
    · exact ciSup_le fun j => le_ciSup (f := X ω) hbd (s j)
  change Measurable fun ω => ⨆ t, X ω t
  simp_rw [he]
  exact Measurable.iSup (f := fun j ω => X ω (s j)) fun j => continuous_abs.measurable.comp ((hm _).sub (hm _))

/-- G3.45 under every physical row law. The drift constant is fixed at H,
and ε may be zero or may end inside the first birth cell. -/
theorem incomingRecord_sup_moment (M : Model d) (n : ℕ) {H ε : ℝ} (hε : ε ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    MemLp (incomingRecordSup M n ε f) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (incomingRecordSup M n ε f) 2 (runLaw M.toSamplerData n) ≤
        (sqrt (8*ε)+driftCoordinateMomentBound M H*ε)*B := by
  let : Nonempty (ClockInterval ε) := ⟨⟨0,le_rfl,hε.1⟩⟩
  let D := M.toSamplerData
  let μ := runLaw D n
  let W := supError ε (fun ω t => sqrt (population n)*birthNoiseAt D n f t ω)
  let V := supError H (fun ω t => recordPredictiveDrift M H n ω t f)
  have hVn (ω) : 0 ≤ V ω := Real.iSup_nonneg fun _ => abs_nonneg _
  obtain ⟨hW,hW2⟩ := incomingInnovation_sup_moment D n hε.1 hf hb
  obtain ⟨hV,hV2⟩ := recordPredictiveDrift_sup_moment M n (hε.1.trans hε.2) hf hb
  have hL : MemLp (W + ε • V) 2 μ := hW.add (hV.const_smul ε)
  have hdom (ω) : ‖incomingRecordSup M n ε f ω‖ ≤ (W + ε • V) ω := by
    have hN : 0 ≤ incomingRecordSup M n ε f ω := Real.iSup_nonneg fun _ => abs_nonneg _
    rw [Real.norm_of_nonneg hN]
    apply ciSup_le
    intro t
    have ht : (t:ℝ) ∈ Icc 0 H := ⟨t.2.1,t.2.2.trans hε.2⟩
    have he := centeredRecord_eq_initial_add_noise_add_drift M ht n ω hf hb
    rw [← centeredRecord_zero_initial M n ω hf hb] at he
    have hi : |∫ s in 0..(t:ℝ),recordPredictiveDrift M H n ω s f| ≤ ε*V ω := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
        (f := fun s => recordPredictiveDrift M H n ω s f) (C := V ω) fun x hx => by
          rw [uIoc_of_le t.2.1] at hx
          exact le_sup_recordPredictiveDrift M n ω ⟨hx.1.le,hx.2.trans ht.2⟩ hf hb
      rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg t.2.1,mul_comm] at h
      exact h.trans (mul_le_mul_of_nonneg_right t.2.2 (hVn ω))
    have hw := (incomingInnovation_sup_grid D n hε.1 hf hb).2.2 ω t
    change |centeredRecord M n ω t f - centeredRecord M n ω 0 f| ≤ W ω + ε*V ω
    rw [he,add_assoc,add_sub_cancel_left]
    exact (abs_add_le ..).trans (add_le_add hw hi)
  refine ⟨hL.mono' (measurable_incomingRecordSup M n hε.1 hf hb).aestronglyMeasurable
    (ae_of_all _ hdom), (lpNorm_mono_real hL hdom).trans ((lpNorm_add_le hW (by norm_num)).trans ?_)⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hε.1]
  exact (add_le_add hW2 (mul_le_mul_of_nonneg_left hV2 hε.1)).trans_eq (by ring)

end NestedSampling
