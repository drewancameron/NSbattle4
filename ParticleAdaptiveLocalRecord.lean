module

public import ParticleAdaptiveLocalSource
public import ParticleAdaptiveMoment
import all ParticleAdaptiveOrbit

/-! # Measurability of the adaptive difference modulus

The depth envelope is deterministic on each row. The strict prior
distance and one-sided mass grids preserve the actual pointwise
supremum, before integration on the product law. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)

def localRecord (F : Fin m → Point d → ℝ) (k : ℕ) (ε : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  ⨆ z : W.LocalIndex F k ε, |S.centeredRecord n ω t (W.localTest F z)|

def localMaximum (F : Fin m → Point d → ℝ) (k : ℕ) (ε : ℝ) (n : ℕ) (H : ℝ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ t : ClockInterval H, S.localRecord W F k ε n ω t

variable {F : Fin m → Point d → ℝ} {ε : ℝ}
variable (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1) (hε : 0 < ε)
include hF hB

private theorem local_bound {k n : ℕ} (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t)
    (z : W.LocalIndex F k ε) :
    |S.centeredRecord n ω t (W.localTest F z)| ≤ 2 * Real.sqrt (population n) * (1+t) * 2 := by
  obtain ⟨hm,h⟩ := W.localTest_properties hF hB z
  exact S.abs_centeredRecord_le n ω ht hm h

theorem le_localRecord {k n : ℕ} (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t)
    (z : W.LocalIndex F k ε) :
    |S.centeredRecord n ω t (W.localTest F z)| ≤ S.localRecord W F k ε n ω t :=
  le_ciSup (f := fun z : W.LocalIndex F k ε => |S.centeredRecord n ω t (W.localTest F z)|)
    ⟨_,forall_mem_range.mpr (S.local_bound W hF hB ω ht)⟩ z

variable [NeZero m]
include hε

theorem localRecord_bounds (k n : ℕ) (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) :
    S.localRecord W F k ε n ω t ∈ Icc 0 (2*Real.sqrt (population n)*(1+H)*2) := by
  let := W.localIndex_nonempty F k hε
  refine ⟨Real.iSup_nonneg (fun _ => abs_nonneg _), ?_⟩
  exact ciSup_le fun z => (S.local_bound W hF hB ω ht.1 z).trans (by gcongr; exact ht.2)

theorem le_localMaximum {k n : ℕ} (ω : Noise M.toSamplerData n) {t H : ℝ} (ht : t ∈ Icc 0 H)
    (z : W.LocalIndex F k ε) :
    |S.centeredRecord n ω t (W.localTest F z)| ≤ S.localMaximum W F k ε n H ω :=
  (S.le_localRecord W hF hB ω ht.1 z).trans
    (le_ciSup (f := fun s : ClockInterval H => S.localRecord W F k ε n ω s)
      ⟨_,forall_mem_range.mpr fun s => (S.localRecord_bounds W hF hB hε k n ω s.2).2⟩ ⟨t,ht⟩)

omit hε [NeZero m] in
theorem lowerSemicontinuous_localRecord (k n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    LowerSemicontinuous (fun t : ClockInterval H => S.localRecord W F k ε n ω t) := by
  exact lowerSemicontinuous_ciSup
    (fun t => ⟨_,forall_mem_range.mpr (S.local_bound W hF hB ω t.2.1)⟩)
    (fun z => (S.continuous_centeredRecord_bounded n ω hH (W.localTest_properties hF hB z).1
      (W.localTest_properties hF hB z).2).abs.lowerSemicontinuous)

theorem intervalIntegrable_localRecord (k n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (S.localRecord W F k ε n ω) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  apply IntegrableOn.mono_set (t := Icc 0 t) _ Ioc_subset_Icc_self
  apply Integrable.of_bound (C := 2*Real.sqrt (population n)*(1+t)*2)
  · apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    exact (S.lowerSemicontinuous_localRecord W hF hB k n ω ht).measurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    obtain ⟨h₀,h₁⟩ := S.localRecord_bounds W hF hB hε k n ω hs
    exact (abs_of_nonneg h₀).trans_le h₁

theorem measurable_localRecord (k n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω => S.localRecord W F k ε n ω t) := by
  let := W.localIndex_nonempty F k hε
  obtain ⟨Q,hQ,hlim⟩ := W.localTest_determined hF hB k hε
  let := hQ.to_subtype
  have he (ω) : S.localRecord W F k ε n ω t = ⨆ q : Q, |S.centeredRecord n ω t (W.localTest F q.val)| := by
    let L (z : W.LocalIndex F k ε) := |S.centeredRecord n ω t (W.localTest F z)|
    have hb : BddAbove (range fun q : Q => L q.val) :=
      ⟨_,forall_mem_range.mpr fun q => S.local_bound W hF hB ω ht q.val⟩
    change (⨆ z, L z) = ⨆ q : Q, L q.val
    have : Nonempty Q := ⟨(hlim (Classical.arbitrary _)).choose 0⟩
    apply le_antisymm
    · apply ciSup_le
      intro z
      obtain ⟨u,hu'⟩ := hlim z
      have hh : Tendsto (fun j => L (u j).val) atTop (𝓝 (L z)) :=
        (S.tendsto_centeredRecord_of_pointwise n (fun i => (W.localTest_properties hF hB i).1)
          (fun i => (W.localTest_properties hF hB i).2) (u := fun j => (u j).val) hu' ω ht).abs
      exact le_of_tendsto hh (Eventually.of_forall fun j => le_ciSup (f := fun q : Q => L q.val) hb (u j))
    · exact ciSup_le fun q => S.le_localRecord W hF hB ω ht q.val
  simp_rw [he]
  apply Measurable.iSup
  intro q
  apply continuous_abs.measurable.comp
  exact S.measurable_centeredRecord_param n measurable_id (t := fun _ => t) measurable_const
    (f := fun _ => W.localTest F q.val) ((W.localTest_properties hF hB q.val).1.comp measurable_snd)

theorem measurable_localMaximum (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (S.localMaximum W F k ε n H) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq (ClockInterval H)
  apply measurable_dense_time_sup (fun ω (t : ClockInterval H) => S.localRecord W F k ε n ω t) s
    (fun t => S.measurable_localRecord W hF hB hε k n t.2.1)
  intro ω
  let L := fun t : ClockInterval H => S.localRecord W F k ε n ω t
  let b := ⨆ j, L (s j)
  have h (t : ClockInterval H) := (S.localRecord_bounds W hF hB hε k n ω t.2).2
  have hb : BddAbove (range (fun j => L (s j))) := ⟨_,forall_mem_range.mpr (fun j => h (s j))⟩
  let : Nonempty (ClockInterval H) := ⟨s 0⟩
  change (⨆ t, L t) = b
  apply le_antisymm
  · apply ciSup_le
    intro t
    exact hs.induction_on (p := fun t => L t ≤ b) t
      ((S.lowerSemicontinuous_localRecord W hF hB k n ω hH).isClosed_preimage b)
      (fun j => le_ciSup (f := fun j => L (s j)) hb j)
  · exact ciSup_le fun j => le_ciSup (f := L) ⟨_,forall_mem_range.mpr h⟩ (s j)


end ParticleReview.AdaptiveRule
