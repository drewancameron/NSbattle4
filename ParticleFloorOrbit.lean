module

public import ParticleAdaptiveOrbit
public import ParticleFloorWords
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
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : FloorWalkFamily M P)

/-- Every possible pre-birth choice on this horizon belongs to the same
deterministic family. The witness can depend on the whole cloud and order. -/
def FloorSelects (H : ℝ) : Prop :=
  ∀ {n k : ℕ}, k ≤ completed n H → ∀ X o, ∃ p, S.select n k X o = W.schedule p

/-- The actual supremum over every mixed word through depth k, at the observation time. -/
def floorWordOrbitRecord (F : Fin m → Point d → ℝ) (k n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  ⨆ z : WalkOrbitIndex P m k, |S.centeredRecord n ω t (W.wordOrbitTest F z)|

/-- The source supremum includes every time, the partial terminal cell, and all real parameters. -/
def floorWordOrbitSource (F : Fin m → Point d → ℝ) (k n : ℕ)
    (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ z : WalkOrbitIndex P m k, supError H (S.interpolatedSource n (W.wordOrbitTest F z)) ω

variable {F : Fin m → Point d → ℝ}

private theorem orbitRecord_bound (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) (z : WalkOrbitIndex P m k) :
    |S.centeredRecord n ω t (W.wordOrbitTest F z)| ≤ 2 * Real.sqrt (population n) * (1+t) := by
  obtain ⟨hm,h⟩ := W.wordOrbitTest_properties hF hB z
  simpa only [mul_one] using S.abs_centeredRecord_le n ω ht hm h

theorem le_floorWordOrbitRecord (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) (z : WalkOrbitIndex P m k) :
    |S.centeredRecord n ω t (W.wordOrbitTest F z)| ≤ S.floorWordOrbitRecord W F k n ω t :=
  le_ciSup (f := fun z : WalkOrbitIndex P m k => |S.centeredRecord n ω t (W.wordOrbitTest F z)|)
    ⟨_,forall_mem_range.mpr (S.orbitRecord_bound W hF hB ω ht)⟩ z

/-- The G3.37 fixed-row envelope is independent of word depth. -/
theorem floorWordOrbitRecord_bounds [NeZero m] (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (k n : ℕ) (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) :
    S.floorWordOrbitRecord W F k n ω t ∈ Icc 0 (2*Real.sqrt (population n)*(1+H)) := by
  refine ⟨(abs_nonneg _).trans (S.le_floorWordOrbitRecord W hF hB ω ht.1 (Classical.arbitrary _)), ?_⟩
  exact ciSup_le fun z => (S.orbitRecord_bound W hF hB ω ht.1 z).trans (by gcongr; exact ht.2)

private theorem orbitSource_bound (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) (z : WalkOrbitIndex P m k) :
    supError H (S.interpolatedSource n (W.wordOrbitTest F z)) ω ≤
      2*Real.sqrt (population n)*(1+H) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  exact ciSup_le fun t => (S.abs_interpolatedSource_unit_le n ω t.2.1 (W.wordOrbitTest_properties hF hB z).2).trans
    (by gcongr; exact t.2.2)

theorem le_floorWordOrbitSource (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) (z : WalkOrbitIndex P m k) :
    supError H (S.interpolatedSource n (W.wordOrbitTest F z)) ω ≤ S.floorWordOrbitSource W F k n H ω :=
  le_ciSup (f := fun z : WalkOrbitIndex P m k => supError H
    (S.interpolatedSource n (W.wordOrbitTest F z)) ω)
    ⟨_,forall_mem_range.mpr (S.orbitSource_bound W hF hB ω hH)⟩ z

theorem floorWordOrbitSource_bounds [NeZero m] (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (k n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    S.floorWordOrbitSource W F k n H ω ∈ Icc 0 (2*Real.sqrt (population n)*(1+H)) := by
  let z := Classical.arbitrary (WalkOrbitIndex P m k)
  exact ⟨(abs_nonneg _).trans ((S.le_source_sup_unit n ω ⟨le_rfl,hH⟩ (W.wordOrbitTest_properties hF hB z).2).trans
    (S.le_floorWordOrbitSource W hF hB ω hH z)),ciSup_le (S.orbitSource_bound W hF hB ω hH)⟩

theorem lowerSemicontinuous_floorWordOrbitRecord [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    LowerSemicontinuous (fun t : ClockInterval H => S.floorWordOrbitRecord W F k n ω t) := by
  exact lowerSemicontinuous_ciSup
    (fun t => ⟨_,forall_mem_range.mpr (S.orbitRecord_bound W hF hB ω t.2.1)⟩)
    (fun z => (S.continuous_centeredRecord_unit n ω hH (W.wordOrbitTest_properties hF hB z).1
      (W.wordOrbitTest_properties hF hB z).2).abs.lowerSemicontinuous)

/-- The maximum-in-time record error is determined by any dense clock sequence,
including when the horizon consists of a single time. -/
theorem floorWordOrbitRecord_time_sup_eq [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (ω : Noise M.toSamplerData n)
    {H : ℝ} (hH : 0 ≤ H) (s : ℕ → ClockInterval H) (hs : DenseRange s) :
    (⨆ t : ClockInterval H, S.floorWordOrbitRecord W F k n ω t) =
      ⨆ j, S.floorWordOrbitRecord W F k n ω (s j) := by
  let L := fun t : ClockInterval H => S.floorWordOrbitRecord W F k n ω t
  let b := ⨆ j, L (s j)
  have h (t : ClockInterval H) := (S.floorWordOrbitRecord_bounds W hF hB k n ω t.2).2
  have hb : BddAbove (range (fun j => L (s j))) := ⟨_,forall_mem_range.mpr (fun j => h (s j))⟩
  let : Nonempty (ClockInterval H) := ⟨s 0⟩
  change (⨆ t, L t) = b
  apply le_antisymm
  · apply ciSup_le
    intro t
    exact hs.induction_on (p := fun t => L t ≤ b) t
      ((S.lowerSemicontinuous_floorWordOrbitRecord W hF hB k n ω hH).isClosed_preimage b)
      (fun j => le_ciSup (f := fun j => L (s j)) hb j)
  · exact ciSup_le fun j => le_ciSup (f := L) ⟨_,forall_mem_range.mpr h⟩ (s j)


theorem floorWordOrbitRecord_eq_grid [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    S.floorWordOrbitRecord W F k n ω t = ⨆ q : WalkGridIndex W.rank m k,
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
  · exact ciSup_le fun q => S.le_floorWordOrbitRecord W hF hB ω ht (W.decode q)

/-- Joint Borel measurability on the physical clock interval and the actual row. -/
theorem measurable_floorWordOrbitRecord [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (H : ℝ) :
    Measurable (fun p : ClockInterval H × Noise M.toSamplerData n => S.floorWordOrbitRecord W F k n p.2 p.1) := by
  have he (p : ClockInterval H × Noise M.toSamplerData n) := S.floorWordOrbitRecord_eq_grid W hF hB k n p.2 p.1.2.1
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

theorem measurable_floorWordOrbitRecord_time_sup [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (fun ω => ⨆ t : ClockInterval H, S.floorWordOrbitRecord W F k n ω t) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq (ClockInterval H)
  apply measurable_dense_time_sup (fun ω (t : ClockInterval H) => S.floorWordOrbitRecord W F k n ω t) s
  · intro t
    change Measurable ((fun p : ClockInterval H × Noise M.toSamplerData n => S.floorWordOrbitRecord W F k n p.2 p.1) ∘ Prod.mk t)
    exact (S.measurable_floorWordOrbitRecord W hF hB k n H).comp (f := Prod.mk t) measurable_prodMk_left
  · exact fun ω => S.floorWordOrbitRecord_time_sup_eq W hF hB k n ω hH s hs

theorem measurable_floorWordOrbitSource [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (S.floorWordOrbitSource W F k n H) :=
  S.measurable_sourceSup_of_pointwise n hH (fun z => (W.wordOrbitTest_properties hF hB z).1)
    (fun z => (W.wordOrbitTest_properties hF hB z).2) W.decode (W.pointwise_approx hF hB)

end ParticleReview.AdaptiveRule
