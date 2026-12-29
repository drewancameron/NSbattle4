module

public import ParticleAdaptiveRecursion
public import WordOrbit
public import ParticleAdaptiveWords
import BirthNoiseLimit
import FluidTrim
import Mathlib.Topology.Semicontinuity.Basic

/-! # G3.37 for the mixed word orbits of an adaptive row

Both suprema include every mass and every walk parameter. The countable reduction uses
approximation from below and therefore keeps ties at atomic transitions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)

/-- Every possible pre-birth choice on this horizon belongs to the same
deterministic family. The witness can depend on the whole cloud and order. -/
def Selects (H : ℝ) : Prop :=
  ∀ {n k : ℕ}, k ≤ completed n H → ∀ X o, ∃ p, S.select n k X o = W.schedule p

/-- The actual supremum over every mixed word through depth k, at the observation time. -/
def wordOrbitRecord (F : Fin m → Point d → ℝ) (k n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  ⨆ z : WalkOrbitIndex P m k, |S.centeredRecord n ω t (W.wordOrbitTest F z)|

/-- The source supremum includes every time, the partial terminal cell, and all real parameters. -/
def wordOrbitSource (F : Fin m → Point d → ℝ) (k n : ℕ)
    (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ z : WalkOrbitIndex P m k, supError H (S.interpolatedSource n (W.wordOrbitTest F z)) ω

variable {F : Fin m → Point d → ℝ}

private theorem orbitRecord_bound (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) (z : WalkOrbitIndex P m k) :
    |S.centeredRecord n ω t (W.wordOrbitTest F z)| ≤ 2 * Real.sqrt (population n) * (1+t) := by
  obtain ⟨hm,h⟩ := W.wordOrbitTest_properties hF hB z
  simpa only [mul_one] using S.abs_centeredRecord_le n ω ht hm h

theorem le_wordOrbitRecord (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) (z : WalkOrbitIndex P m k) :
    |S.centeredRecord n ω t (W.wordOrbitTest F z)| ≤ S.wordOrbitRecord W F k n ω t :=
  le_ciSup (f := fun z : WalkOrbitIndex P m k => |S.centeredRecord n ω t (W.wordOrbitTest F z)|)
    ⟨_,forall_mem_range.mpr (S.orbitRecord_bound W hF hB ω ht)⟩ z

/-- The G3.37 fixed-row envelope is independent of word depth. -/
theorem wordOrbitRecord_bounds [NeZero m] (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (k n : ℕ) (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) :
    S.wordOrbitRecord W F k n ω t ∈ Icc 0 (2*Real.sqrt (population n)*(1+H)) := by
  refine ⟨(abs_nonneg _).trans (S.le_wordOrbitRecord W hF hB ω ht.1 (Classical.arbitrary _)), ?_⟩
  exact ciSup_le fun z => (S.orbitRecord_bound W hF hB ω ht.1 z).trans (by gcongr; exact ht.2)

private theorem orbitSource_bound (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) (z : WalkOrbitIndex P m k) :
    supError H (S.interpolatedSource n (W.wordOrbitTest F z)) ω ≤
      2*Real.sqrt (population n)*(1+H) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  exact ciSup_le fun t => (S.abs_interpolatedSource_unit_le n ω t.2.1 (W.wordOrbitTest_properties hF hB z).2).trans
    (by gcongr; exact t.2.2)

theorem le_wordOrbitSource (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) (z : WalkOrbitIndex P m k) :
    supError H (S.interpolatedSource n (W.wordOrbitTest F z)) ω ≤ S.wordOrbitSource W F k n H ω :=
  le_ciSup (f := fun z : WalkOrbitIndex P m k => supError H
    (S.interpolatedSource n (W.wordOrbitTest F z)) ω)
    ⟨_,forall_mem_range.mpr (S.orbitSource_bound W hF hB ω hH)⟩ z

theorem wordOrbitSource_bounds [NeZero m] (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (k n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    S.wordOrbitSource W F k n H ω ∈ Icc 0 (2*Real.sqrt (population n)*(1+H)) := by
  let z := Classical.arbitrary (WalkOrbitIndex P m k)
  exact ⟨(abs_nonneg _).trans ((S.le_source_sup_unit n ω ⟨le_rfl,hH⟩ (W.wordOrbitTest_properties hF hB z).2).trans
    (S.le_wordOrbitSource W hF hB ω hH z)),ciSup_le (S.orbitSource_bound W hF hB ω hH)⟩

/-- The pathwise slope of the interpolated record is the next birth test. -/
theorem abs_recordAt_sub_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {s t C : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : Point d → ℝ} (hb : ∀ x, |f x| ≤ C) :
    |S.recordAt n ω t f - S.recordAt n ω s f| ≤ C * (t-s) := by
  let p (j : ℕ) := f (S.birth n ω (j+1))
  let g (u : ℝ) := p (completed n u)
  have he {u : ℝ} (hu : 0 ≤ u) :
      S.recordAt n ω u f = S.liveMean n ω 0 f + ∫ v in (0:ℝ)..u, g v := by
    unfold g
    rw [integral_completed_step n p hu]
    simp only [recordAt,recordMean,p,add_div,add_assoc]
    split_ifs with h
    · rw [h,zero_mul,zero_div,add_zero]
    · rfl
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := by
    have hm : Measurable (completed n) := (measurable_const.mul measurable_id).nat_floor
    exact intervalIntegrable_iff.mpr (IntegrableOn.of_bound measure_Ioc_lt_top
      ((Measurable.of_discrete (f := p)).comp hm).aestronglyMeasurable C
      (ae_of_all _ fun _ => hb _))
  rw [he (hs.trans hst),he hs,add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s),← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (C := C) (fun _ _ => hb _)).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr hst)])

/-- Continuity of one bounded Borel coordinate in time holds on every run. -/
theorem continuous_centeredRecord_bounded (n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ}
    (hH : 0 ≤ H) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Continuous (fun t : ClockInterval H => S.centeredRecord n ω t f) := by
  have hr : LipschitzWith B.toNNReal (fun t : ClockInterval H => S.recordAt n ω t f) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [Real.dist_eq, Subtype.dist_eq]
    rcases le_total (t:ℝ) s with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      simpa [max_eq_left ((abs_nonneg _).trans (hB 0))] using S.abs_recordAt_sub_le n ω t.2.1 h hB
    · rw [abs_sub_comm ((s:ℝ)) t, abs_sub_comm (S.recordAt n ω s f), abs_of_nonneg (sub_nonneg.mpr h)]
      simpa [max_eq_left ((abs_nonneg _).trans (hB 0))] using S.abs_recordAt_sub_le n ω s.2.1 h hB
  have hi := intervalIntegrable_fluidInflow M hH hf hB
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hH] at hc
  have hν : Continuous (fun t : ClockInterval H => fluidRecordMean M t f) := by
    have he (t : ClockInterval H) := fluidRecordMean_eq_prior_add_inflow M t.2.1 hf hB
    simp_rw [he]
    exact continuous_const.add (continuousOn_iff_continuous_domRestrict.mp hc)
  exact (hr.continuous.sub hν).const_mul _

theorem continuous_centeredRecord_unit (n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ}
    (hH : 0 ≤ H) {f : Point d → ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ 1) :
    Continuous (fun t : ClockInterval H => S.centeredRecord n ω t f) :=
  S.continuous_centeredRecord_bounded n ω hH hf hB

theorem lowerSemicontinuous_wordOrbitRecord [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    LowerSemicontinuous (fun t : ClockInterval H => S.wordOrbitRecord W F k n ω t) := by
  exact lowerSemicontinuous_ciSup
    (fun t => ⟨_,forall_mem_range.mpr (S.orbitRecord_bound W hF hB ω t.2.1)⟩)
    (fun z => (S.continuous_centeredRecord_unit n ω hH (W.wordOrbitTest_properties hF hB z).1
      (W.wordOrbitTest_properties hF hB z).2).abs.lowerSemicontinuous)

/-- The maximum-in-time record error is determined by any dense clock sequence,
including when the horizon consists of a single time. -/
theorem wordOrbitRecord_time_sup_eq [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (ω : Noise M.toSamplerData n)
    {H : ℝ} (hH : 0 ≤ H) (s : ℕ → ClockInterval H) (hs : DenseRange s) :
    (⨆ t : ClockInterval H, S.wordOrbitRecord W F k n ω t) =
      ⨆ j, S.wordOrbitRecord W F k n ω (s j) := by
  let L := fun t : ClockInterval H => S.wordOrbitRecord W F k n ω t
  let b := ⨆ j, L (s j)
  have h (t : ClockInterval H) := (S.wordOrbitRecord_bounds W hF hB k n ω t.2).2
  have hb : BddAbove (range (fun j => L (s j))) := ⟨_,forall_mem_range.mpr (fun j => h (s j))⟩
  let : Nonempty (ClockInterval H) := ⟨s 0⟩
  change (⨆ t, L t) = b
  apply le_antisymm
  · apply ciSup_le
    intro t
    exact hs.induction_on (p := fun t => L t ≤ b) t
      ((S.lowerSemicontinuous_wordOrbitRecord W hF hB k n ω hH).isClosed_preimage b)
      (fun j => le_ciSup (f := fun j => L (s j)) hb j)
  · exact ciSup_le fun j => le_ciSup (f := L) ⟨_,forall_mem_range.mpr h⟩ (s j)


theorem wordOrbitRecord_eq_grid [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    S.wordOrbitRecord W F k n ω t = ⨆ q : WalkGridIndex W.rank m k,
      |S.centeredRecord n ω t (W.wordOrbitTest F (W.decode q))| := by
  let L (z : WalkOrbitIndex P m k) := |S.centeredRecord n ω t (W.wordOrbitTest F z)|
  have hb : BddAbove (range fun q : WalkGridIndex W.rank m k => L (W.decode q)) :=
    ⟨_,forall_mem_range.mpr fun q => S.orbitRecord_bound W hF hB ω ht (W.decode q)⟩
  change (⨆ z, L z) = ⨆ q : WalkGridIndex W.rank m k, L (W.decode q)
  apply le_antisymm
  · apply ciSup_le
    intro z
    obtain ⟨u,hu⟩ := W.pointwise_approx hF hB z
    have hh : Tendsto (fun j => L (W.decode (u j))) atTop (𝓝 (L z)) :=
      (S.tendsto_centeredRecord_of_pointwise n (fun i => (W.wordOrbitTest_properties hF hB i).1)
        (fun i => (W.wordOrbitTest_properties hF hB i).2) (u := fun j => W.decode (u j)) hu ω ht).abs
    exact le_of_tendsto hh (Eventually.of_forall fun j => le_ciSup (f := fun q : WalkGridIndex W.rank m k =>
      L (W.decode q)) hb (u j))
  · exact ciSup_le fun q => S.le_wordOrbitRecord W hF hB ω ht (W.decode q)

/-- Joint Borel measurability on the physical clock interval and the actual row. -/
theorem measurable_wordOrbitRecord [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (H : ℝ) :
    Measurable (fun p : ClockInterval H × Noise M.toSamplerData n => S.wordOrbitRecord W F k n p.2 p.1) := by
  have he (p : ClockInterval H × Noise M.toSamplerData n) := S.wordOrbitRecord_eq_grid W hF hB k n p.2 p.1.2.1
  simp_rw [he]
  apply Measurable.iSup
  intro q
  have hm := (W.wordOrbitTest_properties hF hB (W.decode q)).1
  apply continuous_abs.measurable.comp
  exact S.measurable_centeredRecord_param n measurable_snd
    (measurable_subtype_coe.comp measurable_fst)
    (f := fun _ : ClockInterval H × Noise M.toSamplerData n => W.wordOrbitTest F (W.decode q))
    (hf := hm.comp measurable_snd)

private theorem measurable_dense_time_sup {Ω T : Type*} [MeasurableSpace Ω]
    (f : Ω → T → ℝ) (s : ℕ → T) (hm : ∀ t, Measurable (fun ω => f ω t))
    (he : ∀ ω, (⨆ t, f ω t) = ⨆ j, f ω (s j)) :
    Measurable (fun ω => ⨆ t, f ω t) := by
  simp_rw [he]
  exact Measurable.iSup (fun j => hm (s j))

theorem measurable_wordOrbitRecord_time_sup [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord W F k n ω t) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq (ClockInterval H)
  apply measurable_dense_time_sup (fun ω (t : ClockInterval H) => S.wordOrbitRecord W F k n ω t) s
  · intro t
    change Measurable ((fun p : ClockInterval H × Noise M.toSamplerData n => S.wordOrbitRecord W F k n p.2 p.1) ∘ Prod.mk t)
    exact (S.measurable_wordOrbitRecord W hF hB k n H).comp (f := Prod.mk t) measurable_prodMk_left
  · exact fun ω => S.wordOrbitRecord_time_sup_eq W hF hB k n ω hH s hs

theorem measurable_wordOrbitSource [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (S.wordOrbitSource W F k n H) :=
  S.measurable_sourceSup_of_pointwise n hH (fun z => (W.wordOrbitTest_properties hF hB z).1)
    (fun z => (W.wordOrbitTest_properties hF hB z).2) W.decode (W.pointwise_approx hF hB)

end ParticleReview.AdaptiveRule
