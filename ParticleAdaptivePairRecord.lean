module

public import ParticleAdaptivePairSource
public import ParticleAdaptiveMoment
import all ParticleAdaptiveOrbit

/-! # The record modulus for a change of covariance at one fixed cut

The terminal inflows have a common strict mass and nearby walks. Their
prefix may contain independent choices at every depth. Countable
determination is pointwise, so it applies to the actual row and its ties. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)

def pairRecord (F : Fin m → Point d → ℝ) (k : ℕ) (ε : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  ⨆ z : W.PairIndex m k ε, |S.centeredRecord n ω t (W.pairTest F z)|

def pairMaximum (F : Fin m → Point d → ℝ) (k : ℕ) (ε : ℝ) (n : ℕ) (H : ℝ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ t : ClockInterval H, S.pairRecord W F k ε n ω t

variable {F : Fin m → Point d → ℝ} {ε : ℝ}
variable (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1) (hε : 0 < ε) (hu : ε ≤ 1)
include hF hB hu

private theorem pair_bound {k n : ℕ} (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t)
    (z : W.PairIndex m k ε) :
    |S.centeredRecord n ω t (W.pairTest F z)| ≤ 2 * Real.sqrt (population n) * (1+t) := by
  obtain ⟨hm,h⟩ := W.pairTest_properties hF hB z
  simpa only [mul_one] using S.abs_centeredRecord_le n ω ht hm (fun x => (h x).trans hu)

theorem le_pairRecord {k n : ℕ} (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t)
    (z : W.PairIndex m k ε) :
    |S.centeredRecord n ω t (W.pairTest F z)| ≤ S.pairRecord W F k ε n ω t :=
  le_ciSup (f := fun z : W.PairIndex m k ε => |S.centeredRecord n ω t (W.pairTest F z)|)
    ⟨_,forall_mem_range.mpr (S.pair_bound W hF hB hu ω ht)⟩ z

variable [NeZero m]
include hε

theorem pairRecord_bounds (k n : ℕ) (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) :
    S.pairRecord W F k ε n ω t ∈ Icc 0 (2*Real.sqrt (population n)*(1+H)) := by
  let := W.pairIndex_nonempty (m := m) k hε
  refine ⟨Real.iSup_nonneg (fun _ => abs_nonneg _), ?_⟩
  exact ciSup_le fun z => (S.pair_bound W hF hB hu ω ht.1 z).trans (by gcongr; exact ht.2)

theorem le_pairMaximum {k n : ℕ} (ω : Noise M.toSamplerData n) {t H : ℝ} (ht : t ∈ Icc 0 H)
    (z : W.PairIndex m k ε) :
    |S.centeredRecord n ω t (W.pairTest F z)| ≤ S.pairMaximum W F k ε n H ω :=
  (S.le_pairRecord W hF hB hu ω ht.1 z).trans
    (le_ciSup (f := fun s : ClockInterval H => S.pairRecord W F k ε n ω s)
      ⟨_,forall_mem_range.mpr fun s => (S.pairRecord_bounds W hF hB hε hu k n ω s.2).2⟩ ⟨t,ht⟩)

omit hε [NeZero m] in
theorem lowerSemicontinuous_pairRecord (k n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    LowerSemicontinuous (fun t : ClockInterval H => S.pairRecord W F k ε n ω t) := by
  exact lowerSemicontinuous_ciSup
    (fun t => ⟨_,forall_mem_range.mpr (S.pair_bound W hF hB hu ω t.2.1)⟩)
    (fun z => (S.continuous_centeredRecord_unit n ω hH (W.pairTest_properties hF hB z).1
      (fun x => ((W.pairTest_properties hF hB z).2 x).trans hu)).abs.lowerSemicontinuous)

theorem intervalIntegrable_pairRecord (k n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (S.pairRecord W F k ε n ω) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  apply IntegrableOn.mono_set (t := Icc 0 t) _ Ioc_subset_Icc_self
  apply Integrable.of_bound (C := 2*Real.sqrt (population n)*(1+t))
  · apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    exact (S.lowerSemicontinuous_pairRecord W hF hB hu k n ω ht).measurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    obtain ⟨h₀,h₁⟩ := S.pairRecord_bounds W hF hB hε hu k n ω hs
    exact (abs_of_nonneg h₀).trans_le h₁

theorem measurable_pairRecord (k n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω => S.pairRecord W F k ε n ω t) := by
  let := W.pairIndex_nonempty (m := m) k hε
  obtain ⟨Q,hQ,hlim⟩ := W.pairTest_determined hF hB k hε
  let := hQ.to_subtype
  have he (ω) : S.pairRecord W F k ε n ω t = ⨆ q : Q, |S.centeredRecord n ω t (W.pairTest F q.val)| := by
    let L (z : W.PairIndex m k ε) := |S.centeredRecord n ω t (W.pairTest F z)|
    have hb : BddAbove (range fun q : Q => L q.val) :=
      ⟨_,forall_mem_range.mpr fun q => S.pair_bound W hF hB hu ω ht q.val⟩
    change (⨆ z, L z) = ⨆ q : Q, L q.val
    have : Nonempty Q := ⟨(hlim (Classical.arbitrary _)).choose 0⟩
    apply le_antisymm
    · apply ciSup_le
      intro z
      obtain ⟨u,hu'⟩ := hlim z
      have hh : Tendsto (fun j => L (u j).val) atTop (𝓝 (L z)) :=
        (S.tendsto_centeredRecord_of_pointwise n (fun i => (W.pairTest_properties hF hB i).1)
          (fun i => (W.pairTest_properties hF hB i).2) (u := fun j => (u j).val) hu' ω ht).abs
      exact le_of_tendsto hh (Eventually.of_forall fun j => le_ciSup (f := fun q : Q => L q.val) hb (u j))
    · exact ciSup_le fun q => S.le_pairRecord W hF hB hu ω ht q.val
  simp_rw [he]
  apply Measurable.iSup
  intro q
  apply continuous_abs.measurable.comp
  exact S.measurable_centeredRecord_param n measurable_id (t := fun _ => t) measurable_const
    (f := fun _ => W.pairTest F q.val) ((W.pairTest_properties hF hB q.val).1.comp measurable_snd)

theorem measurable_pairMaximum (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (S.pairMaximum W F k ε n H) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq (ClockInterval H)
  apply measurable_dense_time_sup (fun ω (t : ClockInterval H) => S.pairRecord W F k ε n ω t) s
    (fun t => S.measurable_pairRecord W hF hB hε hu k n t.2.1)
  intro ω
  let L := fun t : ClockInterval H => S.pairRecord W F k ε n ω t
  let b := ⨆ j, L (s j)
  have h (t : ClockInterval H) := (S.pairRecord_bounds W hF hB hε hu k n ω t.2).2
  have hb : BddAbove (range (fun j => L (s j))) := ⟨_,forall_mem_range.mpr (fun j => h (s j))⟩
  let : Nonempty (ClockInterval H) := ⟨s 0⟩
  change (⨆ t, L t) = b
  apply le_antisymm
  · apply ciSup_le
    intro t
    exact hs.induction_on (p := fun t => L t ≤ b) t
      ((S.lowerSemicontinuous_pairRecord W hF hB hu k n ω hH).isClosed_preimage b)
      (fun j => le_ciSup (f := fun j => L (s j)) hb j)
  · exact ciSup_le fun j => le_ciSup (f := L) ⟨_,forall_mem_range.mpr h⟩ (s j)


end ParticleReview.AdaptiveRule
