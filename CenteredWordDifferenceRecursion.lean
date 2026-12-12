module

public import CenteredClassDrift
public import CenteredClassError
public import WordDifferenceSource

/-! # Centered recursion for strict mixed-word differences (G4.28–29) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m : ℕ}

def wordDifferenceRecord (M : Model d) (F : Fin m → Point d → ℝ)
    (k j : ℕ) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  ⨆ z : WordDifferenceIndex m k j δ, |centeredRecord M n ω t (wordDifferenceTest M F z)|

variable (M : Model d) {F : Fin m → Point d → ℝ}
  (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
include hF hb

private theorem difference_bound {k j n : ℕ} {δ : ℝ} (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) (z : WordDifferenceIndex m k j δ) :
    |centeredRecord M n ω t (wordDifferenceTest M F z)| ≤ 2*sqrt (population n)*(1+t)*2 :=
  abs_centeredRecord_le M n ω ht (wordDifferenceTest_properties M hF hb z).1
    (wordDifferenceTest_properties M hF hb z).2

theorem le_wordDifferenceRecord {k j n : ℕ} {δ : ℝ} (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) (z : WordDifferenceIndex m k j δ) :
    |centeredRecord M n ω t (wordDifferenceTest M F z)| ≤ wordDifferenceRecord M F k j δ n ω t :=
  le_ciSup (f := fun z : WordDifferenceIndex m k j δ => |centeredRecord M n ω t (wordDifferenceTest M F z)|)
    ⟨_,forall_mem_range.mpr (difference_bound M hF hb ω ht)⟩ z

variable [NeZero m]

theorem wordDifferenceRecord_bounds (k j : ℕ) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) :
    wordDifferenceRecord M F k j δ n ω t ∈ Icc 0 (2*sqrt (population n)*(1+H)*2) := by
  refine ⟨(abs_nonneg _).trans (le_wordDifferenceRecord M hF hb ω ht.1 (Classical.arbitrary _)), ?_⟩
  exact ciSup_le fun z => (difference_bound M hF hb ω ht.1 z).trans (by gcongr; exact ht.2)

omit [NeZero m] in
theorem lowerSemicontinuous_wordDifferenceRecord (k j : ℕ) (δ : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    LowerSemicontinuous (fun t : ClockInterval H => wordDifferenceRecord M F k j δ n ω t) :=
  lowerSemicontinuous_ciSup
    (fun t => ⟨_,forall_mem_range.mpr (difference_bound M hF hb ω t.2.1)⟩)
    (fun z => (continuous_centeredRecord_bounded M n ω hH (wordDifferenceTest_properties M hF hb z).1
      (wordDifferenceTest_properties M hF hb z).2).abs.lowerSemicontinuous)

theorem intervalIntegrable_wordDifferenceRecord (k j : ℕ) (δ : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (wordDifferenceRecord M F k j δ n ω) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  apply IntegrableOn.mono_set (t := Icc 0 t) _ Ioc_subset_Icc_self
  apply Integrable.of_bound (C := 2*sqrt (population n)*(1+t)*2)
  · apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    exact (lowerSemicontinuous_wordDifferenceRecord M hF hb k j δ n ω ht).measurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    have h := wordDifferenceRecord_bounds M hF hb k j δ n ω hs
    exact (abs_of_nonneg h.1).trans_le h.2

theorem measurable_wordDifferenceRecord (k j : ℕ) (δ : ℝ) (n : ℕ) (H : ℝ) :
    Measurable (fun p : ClockInterval H × Noise M.toSamplerData n => wordDifferenceRecord M F k j δ n p.2 p.1) := by
  obtain ⟨Q,hQ,h⟩ := wordDifferenceTest_countably_determined M F hF hb k j δ
  let : Countable Q := hQ.to_subtype
  let : Nonempty Q := ⟨(h (Classical.arbitrary _)).choose 0⟩
  let G (z : WordDifferenceIndex m k j δ) := wordDifferenceTest M F z
  have hG := fun z : WordDifferenceIndex m k j δ => wordDifferenceTest_properties M hF hb z
  have he (p : ClockInterval H × Noise M.toSamplerData n) :
      wordDifferenceRecord M F k j δ n p.2 p.1 = ⨆ q : Q, |centeredRecord M n p.2 p.1 (G q.val)| := by
    have hsup : BddAbove (range fun q : Q => |centeredRecord M n p.2 p.1 (G q.val)|) :=
      ⟨_,forall_mem_range.mpr fun q => difference_bound M hF hb p.2 p.1.2.1 q.val⟩
    refine le_antisymm (ciSup_le fun z => ?_) (ciSup_le fun q =>
      le_wordDifferenceRecord M hF hb p.2 p.1.2.1 q.val)
    obtain ⟨u,hu⟩ := h z
    have hh (μ : Measure (Point d)) [IsFiniteMeasure μ] :
        Tendsto (fun i => ∫ x, G (u i).val x ∂μ) atTop (𝓝 (∫ x, G z x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 2) (fun i => (hG _).1.aestronglyMeasurable)
        (integrable_const _) (fun _ => ae_of_all _ (hG _).2) (ae_of_all _ hu)
    have hm (q) : (∫ x, G q x ∂(recordMeasureAt M n p.2 p.1 : Measure (Point d))) =
        recordAt M n p.2 p.1 (G q) := integral_recordMeasureAt_bounded M n p.2 p.1.2.1 (hG q).1 (hG q).2
    have hlim : Tendsto (fun i => centeredRecord M n p.2 p.1 (G (u i).val)) atTop
        (𝓝 (centeredRecord M n p.2 p.1 (G z))) := by
      simpa only [centeredRecord,hm,integral_fluidRecordLaw] using
        ((hh (recordMeasureAt M n p.2 p.1)).sub (hh (fluidRecordLaw M p.1))).const_mul (sqrt (population n))
    exact le_of_tendsto hlim.abs (Eventually.of_forall fun i => le_ciSup (f := fun q : Q =>
      |centeredRecord M n p.2 p.1 (G q.val)|) hsup (u i))
  simp_rw [he]
  apply Measurable.iSup
  intro q
  apply continuous_abs.measurable.comp
  exact measurable_centeredRecord_param M n measurable_snd
    (measurable_subtype_coe.comp measurable_fst)
    (f := fun _ : ClockInterval H × Noise M.toSamplerData n => G q.val)
    (hf := (hG q.val).1.comp measurable_snd)

omit [NeZero m] in
theorem le_wordDifferenceSource {k j n : ℕ} {δ : ℝ} (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) (z : WordDifferenceIndex m k j δ) :
    |interpolatedSource M.toSamplerData n (wordDifferenceTest M F z) ω t| ≤
      wordDifferenceSource M F k j δ n H ω := by
  let G := fun z : WordDifferenceIndex m k j δ => wordDifferenceTest M F z
  have hG (z) := wordDifferenceTest_properties M hF hb (k := k) (j := j) (δ := δ) z
  have hH := ht.1.trans ht.2
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  apply (abs_interpolatedSource_le_supError _ n (G z) ω (⟨t,ht⟩ : ClockInterval H)).trans
  apply le_ciSup (f := fun z => supError H (interpolatedSource M.toSamplerData n (G z)) ω) _ z
  refine ⟨2*(2*sqrt (population n)*(1+H)),forall_mem_range.mpr fun i => ciSup_le fun s => ?_⟩
  have hhalf (x) : |G i x / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    change |wordDifferenceTest M F i x| / 2 ≤ 1
    linarith [(hG i).2 x]
  change |interpolatedSource _ n (wordDifferenceTest M F i) ω s| ≤ _
  rw [source_double _ n (hG i).1 (hG i).2, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((abs_interpolatedSource_unit_le _ n ω s.2.1 hhalf).trans
    (by gcongr; exact s.2.2)) (by norm_num)

omit [NeZero m] hF hb in
/-- Integrate G4.28 at one test. The next class only has to dominate
the inflow term and have an integrable time envelope. -/
theorem centeredRecord_small_test_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {g : Point d → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, |g x| ≤ B) {a : ℝ} (ha : (∫ x, |g x| ∂M.prior) ≤ a)
    {R : ℝ → ℝ} (hR : IntervalIntegrable R volume 0 t)
    (hInfl : ∀ s ∈ Icc 0 t, ∀ q ∈ Icc (0:ℝ) 1,
      |centeredRecord M n ω s (cutTest M q (replacementTest M q g))| ≤ R s) :
    |centeredRecord M n ω t g| ≤
      (|interpolatedSource M.toSamplerData n g ω t| + centeredClassError M n H a B ω) +
      ∫ s in 0..t, R s := by
  let N := population n
  let Q := scaledCurrentCutoffGrid M n H ω
  let α := historicalAtomMaximum M n ⌈N*H⌉₊ ω
  let E := B * (exp (2*H) * Q^2 / (2*sqrt N) + sqrt N * α + 6 / sqrt N)
  let D := fun s => recordPredictiveDrift M H n ω s g
  let W := fun s => cutoffStripMean M n ω g (completed n s)
  have hN : 0 < N := by unfold N population; positivity
  have hQ : 0 ≤ Q := scaledCurrentCutoffGrid_nonneg M n H ω
  have hα : 0 ≤ α := historicalAtomMaximum_nonneg M n _ ω
  have hB₀ := (abs_nonneg _).trans (hB 0)
  have hE : 0 ≤ E := by unfold E; positivity
  obtain ⟨hi,hstrip⟩ := integrated_cutoffStripMean_le M n ω ht hg hB
  have hW : IntervalIntegrable W volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hi.mono_set Ioc_subset_Icc_self)
  have hw : sqrt N * (∫ s in 0..t, W s) ≤ 2*exp (2*H)*a*(Q + 1/sqrt N) := by
    rw [intervalIntegral.integral_of_le ht.1, setIntegral_congr_set Ioc_ae_eq_Icc]
    apply hstrip.trans
    rw [mul_right_comm (2 * exp (2*H))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)
  have hD : IntervalIntegrable D volume 0 t := intervalIntegrable_recordPredictiveDrift M n ω ht hg hB
  have hd : |∫ s in 0..t, D s| ≤ (∫ s in 0..t, R s) + sqrt N * (∫ s in 0..t, W s) + H*E := by
    have hI := hR.add (hW.const_mul (sqrt N))
    apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    apply (intervalIntegral.integral_mono_on ht.1 hD.abs
      (hI.add (intervalIntegrable_const (c := E))) ?_).trans
    · rw [intervalIntegral.integral_add hI intervalIntegrable_const,
        intervalIntegral.integral_add hR (hW.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right ht.2 hE) _
    · intro s hs
      exact (abs_recordPredictiveDrift_centered_le M n ω ⟨hs.1, hs.2.trans ht.2⟩ hg hB).trans
        (add_le_add_left (add_le_add_left (hInfl s hs _ (currentMass_bounds M n ω _)) _) _)
  have hrec : centeredRecord M n ω t g = interpolatedSource M.toSamplerData n g ω t + ∫ s in 0..t, D s :=
    centeredRecord_eq_initial_add_noise_add_drift M ht n ω hg hB
  rw [hrec]
  apply (abs_add_le ..).trans
  apply (add_le_add le_rfl (hd.trans (add_le_add_left (add_le_add_right hw _) _))).trans_eq
  change _ = (_ + (2*exp (2*H)*a*(Q+1/sqrt N) +
    B*(H*exp (2*H)*Q^2/(2*sqrt N) + H*(sqrt N*α) + 6*H/sqrt N))) + _
  unfold E
  ring

/-- G4.28 on the mixed-word difference family. Every adaptive inflow is
prepended with the same mass parameter on the two words. -/
theorem wordDifferenceRecord_drift_recursion (k j : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) :
    wordDifferenceRecord M F k j δ n ω t ≤
      (wordDifferenceSource M F k j δ n H ω + centeredClassError M n H (2*(wordDifferenceRadius M k δ)^2) 2 ω) +
      ∫ s in 0..t, wordDifferenceRecord M F k (j+1) δ n ω s := by
  apply ciSup_le
  intro z
  obtain ⟨hg,hB⟩ := wordDifferenceTest_properties M hF hb z
  apply (centeredRecord_small_test_le M n ω ht hg hB
    (integral_abs_wordDifferenceTest_le M hF hb hδ z)
    (intervalIntegrable_wordDifferenceRecord M hF hb k (j+1) δ n ω ht.1) ?_).trans
  · exact add_le_add_left (add_le_add_left (le_wordDifferenceSource M hF hb ω ht z) _) _
  · intro s hs q hq
    have h := le_wordDifferenceRecord M hF hb ω hs.1 (z.prepend ⟨q,hq⟩)
    rw [wordDifferenceTest_prepend M hF hb] at h
    exact h

end NestedSampling
