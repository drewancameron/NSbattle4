module

public import RefreshDifferenceSource
import FluidWeakEquation
import Mathlib.Topology.Semicontinuity.Basic

/-! # Strict-radius record differences for scheduled moves (G4.14)

The supremum takes all pairs with a common inflow prefix. Lower
semicontinuity recovers the time supremum from every dense clock sequence.
The countable grids of pairs approximate both words from below. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)

section
def wordDifferenceRecord (F : Fin m → Point d → ℝ)
    (k j : ℕ) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  ⨆ z : WordDifferenceIndex m k j δ, |S.centeredRecord n ω t (S.wordDifferenceTest F z)|

variable {F : Fin m → Point d → ℝ}
  (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
include hF hb

private theorem difference_bound {k j n : ℕ} {δ : ℝ} (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) (z : WordDifferenceIndex m k j δ) :
    |S.centeredRecord n ω t (S.wordDifferenceTest F z)| ≤ 2*sqrt (population n)*(1+t)*2 :=
  S.abs_centeredRecord_le n ω ht (S.wordDifferenceTest_properties hF hb z).1
    (S.wordDifferenceTest_properties hF hb z).2

theorem le_wordDifferenceRecord {k j n : ℕ} {δ : ℝ} (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) (z : WordDifferenceIndex m k j δ) :
    |S.centeredRecord n ω t (S.wordDifferenceTest F z)| ≤ S.wordDifferenceRecord F k j δ n ω t :=
  le_ciSup (f := fun z : WordDifferenceIndex m k j δ => |S.centeredRecord n ω t (S.wordDifferenceTest F z)|)
    ⟨_,forall_mem_range.mpr (S.difference_bound hF hb ω ht)⟩ z

variable [NeZero m]

theorem wordDifferenceRecord_bounds (k j : ℕ) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) :
    S.wordDifferenceRecord F k j δ n ω t ∈ Icc 0 (2*sqrt (population n)*(1+H)*2) := by
  refine ⟨(abs_nonneg _).trans (S.le_wordDifferenceRecord hF hb ω ht.1 (Classical.arbitrary _)), ?_⟩
  exact ciSup_le fun z => (S.difference_bound hF hb ω ht.1 z).trans (by gcongr; exact ht.2)

omit [NeZero m] in
theorem lowerSemicontinuous_wordDifferenceRecord (k j : ℕ) (δ : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    LowerSemicontinuous (fun t : ClockInterval H => S.wordDifferenceRecord F k j δ n ω t) :=
  lowerSemicontinuous_ciSup
    (fun t => ⟨_,forall_mem_range.mpr (S.difference_bound hF hb ω t.2.1)⟩)
    (fun z => (S.continuous_centeredRecord_bounded n ω hH (S.wordDifferenceTest_properties hF hb z).1
      (S.wordDifferenceTest_properties hF hb z).2).abs.lowerSemicontinuous)

theorem intervalIntegrable_wordDifferenceRecord (k j : ℕ) (δ : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (S.wordDifferenceRecord F k j δ n ω) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  apply IntegrableOn.mono_set (t := Icc 0 t) _ Ioc_subset_Icc_self
  apply Integrable.of_bound (C := 2*sqrt (population n)*(1+t)*2)
  · apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    exact (S.lowerSemicontinuous_wordDifferenceRecord hF hb k j δ n ω ht).measurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    have h := S.wordDifferenceRecord_bounds hF hb k j δ n ω hs
    exact (abs_of_nonneg h.1).trans_le h.2

theorem measurable_wordDifferenceRecord (k j : ℕ) (δ : ℝ) (n : ℕ) (H : ℝ) :
    Measurable (fun p : ClockInterval H × Noise M.toSamplerData n => S.wordDifferenceRecord F k j δ n p.2 p.1) := by
  obtain ⟨Q,hQ,h⟩ := S.wordDifferenceTest_countably_determined F hF hb k j δ
  let : Countable Q := hQ.to_subtype
  let : Nonempty Q := ⟨(h (Classical.arbitrary _)).choose 0⟩
  let G (z : WordDifferenceIndex m k j δ) := S.wordDifferenceTest F z
  have hG := fun z : WordDifferenceIndex m k j δ => S.wordDifferenceTest_properties hF hb z
  have he (p : ClockInterval H × Noise M.toSamplerData n) :
      S.wordDifferenceRecord F k j δ n p.2 p.1 = ⨆ q : Q, |S.centeredRecord n p.2 p.1 (G q.val)| := by
    have hsup : BddAbove (range fun q : Q => |S.centeredRecord n p.2 p.1 (G q.val)|) :=
      ⟨_,forall_mem_range.mpr fun q => S.difference_bound hF hb p.2 p.1.2.1 q.val⟩
    refine le_antisymm (ciSup_le fun z => ?_) (ciSup_le fun q =>
      S.le_wordDifferenceRecord hF hb p.2 p.1.2.1 q.val)
    obtain ⟨u,hu⟩ := h z
    have hlim := S.tendsto_centeredRecord_of_pointwise n (G := G) (fun i => (hG i).1)
      (fun i => (hG i).2) (u := fun j => (u j).val) (z := z) hu p.2 p.1.2.1
    exact le_of_tendsto hlim.abs (Eventually.of_forall fun i => le_ciSup (f := fun q : Q =>
      |S.centeredRecord n p.2 p.1 (G q.val)|) hsup (u i))
  simp_rw [he]
  apply Measurable.iSup
  intro q
  apply continuous_abs.measurable.comp
  exact S.measurable_centeredRecord_param n measurable_snd
    (measurable_subtype_coe.comp measurable_fst)
    (f := fun _ : ClockInterval H × Noise M.toSamplerData n => G q.val)
    (hf := (hG q.val).1.comp measurable_snd)

omit [NeZero m] in
theorem le_wordDifferenceSource {k j n : ℕ} {δ : ℝ} (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) (z : WordDifferenceIndex m k j δ) :
    |S.interpolatedSource n (S.wordDifferenceTest F z) ω t| ≤
      S.wordDifferenceSource F k j δ n H ω := by
  let G := fun z : WordDifferenceIndex m k j δ => S.wordDifferenceTest F z
  have hG (z) := S.wordDifferenceTest_properties hF hb (k := k) (j := j) (δ := δ) z
  have hH := ht.1.trans ht.2
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  apply (S.abs_interpolatedSource_le_supError n (G z) ω (⟨t,ht⟩ : ClockInterval H)).trans
  apply le_ciSup (f := fun z => supError H (S.interpolatedSource n (G z)) ω) _ z
  refine ⟨2*(2*sqrt (population n)*(1+H)),forall_mem_range.mpr fun i => ciSup_le fun s => ?_⟩
  have hhalf (x) : |G i x / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    change |S.wordDifferenceTest F i x| / 2 ≤ 1
    linarith [(hG i).2 x]
  change |S.interpolatedSource n (S.wordDifferenceTest F i) ω s| ≤ _
  rw [S.source_double n (hG i).1 (hG i).2, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((S.abs_interpolatedSource_unit_le n ω s.2.1 hhalf).trans
    (by gcongr; exact s.2.2)) (by norm_num)

end

theorem wordDifferenceRecord_time_sup_eq [NeZero m] {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k j : ℕ) (δ : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H)
    (s : ℕ → ClockInterval H) (hs : DenseRange s) :
    (⨆ t : ClockInterval H, S.wordDifferenceRecord F k j δ n ω t) =
      ⨆ i, S.wordDifferenceRecord F k j δ n ω (s i) := by
  let L := fun t : ClockInterval H => S.wordDifferenceRecord F k j δ n ω t
  let b := ⨆ i, L (s i)
  have h (t : ClockInterval H) := (S.wordDifferenceRecord_bounds hF hb k j δ n ω t.2).2
  have hs' : BddAbove (range (fun i => L (s i))) := ⟨_,forall_mem_range.mpr (fun i => h (s i))⟩
  let : Nonempty (ClockInterval H) := ⟨s 0⟩
  change (⨆ t, L t) = b
  apply le_antisymm
  · apply ciSup_le
    intro t
    exact hs.induction_on (p := fun t => L t ≤ b) t
      ((S.lowerSemicontinuous_wordDifferenceRecord hF hb k j δ n ω hH).isClosed_preimage b)
      (fun i => le_ciSup (f := fun i => L (s i)) hs' i)
  · exact ciSup_le fun i => le_ciSup (f := L) ⟨_,forall_mem_range.mpr h⟩ (s i)

theorem measurable_wordDifferenceRecord_time_sup [NeZero m]
    {F : Fin m → Point d → ℝ} (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (k j : ℕ) (δ : ℝ) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (fun ω => ⨆ t : ClockInterval H, S.wordDifferenceRecord F k j δ n ω t) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq (ClockInterval H)
  simp_rw [fun ω => S.wordDifferenceRecord_time_sup_eq hF hb k j δ n ω hH s hs]
  exact Measurable.iSup fun i =>
    (S.measurable_wordDifferenceRecord hF hb k j δ n H).comp (f := Prod.mk (s i)) measurable_prodMk_left

/-- Inclusion of the strict-radius classes is pointwise, including at a realized random radius. -/
theorem wordDifferenceRecord_mono_radius [NeZero m] {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k j : ℕ) {δ δ' : ℝ}
    (hδ : δ ≤ δ') (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    S.wordDifferenceRecord F k j δ n ω t ≤ S.wordDifferenceRecord F k j δ' n ω t := by
  apply ciSup_le
  intro z
  exact S.le_wordDifferenceRecord hF hb ω ht
    (⟨z.leaf,z.prefix,z.body,z.hp,z.hk,fun q hq => (z.close q hq).trans_le hδ⟩ :
      WordDifferenceIndex m k j δ')

theorem wordDifferenceRecord_zero_depth [NeZero m] (F : Fin m → Point d → ℝ)
    (j : ℕ) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    S.wordDifferenceRecord F 0 j δ n ω t = 0 := by
  have he (z : WordDifferenceIndex m 0 j δ) : S.wordDifferenceTest F z = fun _ => 0 := by
    have h : z.body = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z.hk)
    funext x
    simp [wordDifferenceTest,WordDifferenceIndex.leftWord,WordDifferenceIndex.rightWord,h]
  simp [wordDifferenceRecord,he,centeredRecord,recordAt,recordMean,liveMean,fluidRecordMean]


/-- Exact linearity of the physical centered record for bounded measurable tests. -/
theorem centeredRecord_sub_bounded (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (_ht : 0 ≤ t) {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B C : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C) :
    S.centeredRecord n ω t (fun x => f x - g x) =
      S.centeredRecord n ω t f - S.centeredRecord n ω t g := by
  have hsub (μ : Measure (Point d)) [IsFiniteMeasure μ] :
      (∫ x, f x - g x ∂μ) = (∫ x, f x ∂μ) - ∫ x, g x ∂μ :=
    integral_sub (.of_bound hf.aestronglyMeasurable _ (ae_of_all _ bf))
      (.of_bound hg.aestronglyMeasurable _ (ae_of_all _ bg))
  unfold centeredRecord
  rw [← integral_fluidRecordLaw, ← integral_fluidRecordLaw M t f, ← integral_fluidRecordLaw M t g,
    hsub]
  simp only [recordAt,recordMean,liveMean,Finset.sum_sub_distrib]
  split <;> ring

/-- The complement estimate in G4.33 uses the original depth k when no prefix was added. -/
theorem wordDifferenceRecord_le_twice_orbit [NeZero m] {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k : ℕ) (δ : ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    S.wordDifferenceRecord F k 0 δ n ω t ≤ 2*S.wordOrbitRecord F k n ω t := by
  apply ciSup_le
  intro z
  have hp : z.prefix = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z.hp)
  let l : WordOrbitIndex m k := ⟨z.leaf,z.leftWord,by simpa [WordDifferenceIndex.leftWord,hp] using z.hk⟩
  let r : WordOrbitIndex m k := ⟨z.leaf,z.rightWord,by simpa [WordDifferenceIndex.rightWord,hp] using z.hk⟩
  obtain ⟨hl,bl⟩ := S.wordOrbitTest_properties hF hb l
  obtain ⟨hr,br⟩ := S.wordOrbitTest_properties hF hb r
  change |S.centeredRecord n ω t (fun x => S.wordOrbitTest F l x - S.wordOrbitTest F r x)| ≤ _
  rw [S.centeredRecord_sub_bounded n ω ht hl hr bl br, two_mul]
  exact (abs_sub ..).trans (add_le_add (S.le_wordOrbitRecord hF hb ω ht l)
    (S.le_wordOrbitRecord hF hb ω ht r))

end NestedSampling.RefreshSchedule
