module

public import RefreshApproximation
public import WordOrbit
public import RefreshTests
import BirthNoiseLimit
import FluidTrim
import Mathlib.Topology.Semicontinuity.Basic

/-! # G3.37 for the mixed word orbits of an ordered schedule

Both suprema include every real mass parameter. The countable reduction uses
approximation from below and therefore keeps ties at atomic transitions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)

def wordOrbitTest (F : Fin m → Point d → ℝ) {k : ℕ}
    (z : WordOrbitIndex m k) : Point d → ℝ := refreshWordTest M S.moves (F z.1) z.2.val

/-- The actual supremum over every mixed word through depth k, at the observation time. -/
def wordOrbitRecord (F : Fin m → Point d → ℝ) (k n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  ⨆ z : WordOrbitIndex m k, |S.centeredRecord n ω t (S.wordOrbitTest F z)|

/-- The source supremum includes every time, the partial terminal cell, and all real parameters. -/
def wordOrbitSource (F : Fin m → Point d → ℝ) (k n : ℕ)
    (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ z : WordOrbitIndex m k, supError H (S.interpolatedSource n (S.wordOrbitTest F z)) ω

variable {F : Fin m → Point d → ℝ}

theorem wordOrbitTest_properties (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k : ℕ} (z : WordOrbitIndex m k) :
    Measurable (S.wordOrbitTest F z) ∧ ∀ x, |S.wordOrbitTest F z x| ≤ 1 :=
  refreshWordTest_measurable_bound M S.moves S.markov_moves (hF _) (hB _) _

private theorem orbitRecord_bound (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) (z : WordOrbitIndex m k) :
    |S.centeredRecord n ω t (S.wordOrbitTest F z)| ≤ 2 * Real.sqrt (population n) * (1+t) := by
  obtain ⟨hm,h⟩ := S.wordOrbitTest_properties hF hB z
  simpa only [mul_one] using S.abs_centeredRecord_le n ω ht hm h

theorem le_wordOrbitRecord (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) (z : WordOrbitIndex m k) :
    |S.centeredRecord n ω t (S.wordOrbitTest F z)| ≤ S.wordOrbitRecord F k n ω t :=
  le_ciSup (f := fun z : WordOrbitIndex m k => |S.centeredRecord n ω t (S.wordOrbitTest F z)|)
    ⟨_,forall_mem_range.mpr (S.orbitRecord_bound hF hB ω ht)⟩ z

/-- The G3.37 fixed-row envelope is independent of word depth. -/
theorem wordOrbitRecord_bounds [NeZero m] (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (k n : ℕ) (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) :
    S.wordOrbitRecord F k n ω t ∈ Icc 0 (2*Real.sqrt (population n)*(1+H)) := by
  refine ⟨(abs_nonneg _).trans (S.le_wordOrbitRecord hF hB ω ht.1 (Classical.arbitrary _)), ?_⟩
  exact ciSup_le fun z => (S.orbitRecord_bound hF hB ω ht.1 z).trans (by gcongr; exact ht.2)

/-- The actual single-test source is bounded uniformly over the full Borel unit ball. -/
theorem abs_interpolatedSource_unit_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |S.interpolatedSource n f ω t| ≤ 2 * Real.sqrt (population n) * (1+t) := by
  let N := population n
  let k := completed n t
  let θ := N*t-k
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have hi : |S.liveMean n ω 0 f| ≤ 1 := by
    change |(∑ i : Label n, f (ω.1 i)) / N| ≤ 1
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hf (ω.1 i))).trans_eq
      (by simp [N,population,Label]))
  have hp : |∫ x, f x ∂M.prior| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (f := f) (μ := M.prior) (C := 1) (ae_of_all _ hf)
  have hb (j) : |S.birthInnovation n j f ω| ≤ 2 := by simpa using S.abs_birthInnovation_le n j f hf ω
  have hsum : |S.birthNoiseSum n f k ω| ≤ (k:ℝ)*2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hb j).trans_eq (by simp))
  have hnoise : |S.birthNoiseAt n f t ω| ≤ 2*t := by
    change |(S.birthNoiseSum n f k ω + θ * S.birthInnovation n k f ω) / N| ≤ _
    rw [abs_div,abs_of_pos hN,div_le_iff₀ hN]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg hθ]
    apply (add_le_add hsum (mul_le_mul_of_nonneg_left (hb k) hθ)).trans
    dsimp [θ]; linarith
  unfold interpolatedSource
  apply (abs_add_le ..).trans
  simp only [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hbase := (abs_sub ..).trans (add_le_add hi hp)
  exact (add_le_add (mul_le_mul_of_nonneg_left hbase (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hnoise (Real.sqrt_nonneg _))).trans_eq (by ring)

private theorem orbitSource_bound (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) (z : WordOrbitIndex m k) :
    supError H (S.interpolatedSource n (S.wordOrbitTest F z)) ω ≤
      2*Real.sqrt (population n)*(1+H) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  exact ciSup_le fun t => (S.abs_interpolatedSource_unit_le n ω t.2.1 (S.wordOrbitTest_properties hF hB z).2).trans
    (by gcongr; exact t.2.2)

theorem le_wordOrbitSource (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) (z : WordOrbitIndex m k) :
    supError H (S.interpolatedSource n (S.wordOrbitTest F z)) ω ≤ S.wordOrbitSource F k n H ω :=
  le_ciSup (f := fun z : WordOrbitIndex m k => supError H
    (S.interpolatedSource n (S.wordOrbitTest F z)) ω)
    ⟨_,forall_mem_range.mpr (S.orbitSource_bound hF hB ω hH)⟩ z

theorem le_source_sup_unit (n : ℕ) (ω : Noise M.toSamplerData n) {H t : ℝ}
    (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hB : ∀ x, |f x| ≤ 1) :
    |S.interpolatedSource n f ω t| ≤ supError H (S.interpolatedSource n f) ω := by
  apply le_ciSup (f := fun u : ClockInterval H => |S.interpolatedSource n f ω u|) _ (⟨t,ht⟩ : ClockInterval H)
  exact ⟨2*Real.sqrt (population n)*(1+H),forall_mem_range.mpr fun s =>
    (S.abs_interpolatedSource_unit_le n ω s.2.1 hB).trans (by gcongr; exact s.2.2)⟩

theorem wordOrbitSource_bounds [NeZero m] (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (k n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    S.wordOrbitSource F k n H ω ∈ Icc 0 (2*Real.sqrt (population n)*(1+H)) := by
  let z := Classical.arbitrary (WordOrbitIndex m k)
  exact ⟨(abs_nonneg _).trans ((S.le_source_sup_unit n ω ⟨le_rfl,hH⟩ (S.wordOrbitTest_properties hF hB z).2).trans
    (S.le_wordOrbitSource hF hB ω hH z)),ciSup_le (S.orbitSource_bound hF hB ω hH)⟩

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
    LowerSemicontinuous (fun t : ClockInterval H => S.wordOrbitRecord F k n ω t) := by
  exact lowerSemicontinuous_ciSup
    (fun t => ⟨_,forall_mem_range.mpr (S.orbitRecord_bound hF hB ω t.2.1)⟩)
    (fun z => (S.continuous_centeredRecord_unit n ω hH (S.wordOrbitTest_properties hF hB z).1
      (S.wordOrbitTest_properties hF hB z).2).abs.lowerSemicontinuous)

/-- The maximum-in-time record error is determined by any dense clock sequence,
including when the horizon consists of a single time. -/
theorem wordOrbitRecord_time_sup_eq [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (ω : Noise M.toSamplerData n)
    {H : ℝ} (hH : 0 ≤ H) (s : ℕ → ClockInterval H) (hs : DenseRange s) :
    (⨆ t : ClockInterval H, S.wordOrbitRecord F k n ω t) =
      ⨆ j, S.wordOrbitRecord F k n ω (s j) := by
  let L := fun t : ClockInterval H => S.wordOrbitRecord F k n ω t
  let b := ⨆ j, L (s j)
  have h (t : ClockInterval H) := (S.wordOrbitRecord_bounds hF hB k n ω t.2).2
  have hb : BddAbove (range (fun j => L (s j))) := ⟨_,forall_mem_range.mpr (fun j => h (s j))⟩
  let : Nonempty (ClockInterval H) := ⟨s 0⟩
  change (⨆ t, L t) = b
  apply le_antisymm
  · apply ciSup_le
    intro t
    exact hs.induction_on (p := fun t => L t ≤ b) t
      ((S.lowerSemicontinuous_wordOrbitRecord hF hB k n ω hH).isClosed_preimage b)
      (fun j => le_ciSup (f := fun j => L (s j)) hb j)
  · exact ciSup_le fun j => le_ciSup (f := L) ⟨_,forall_mem_range.mpr h⟩ (s j)


/-- Rational approximants converge at fixed time on each realized run, under the
actual empirical and deterministic finite measures. -/
theorem tendsto_centeredRecord_wordOrbitApprox (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) {k n : ℕ} (z : WordOrbitIndex m k) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun j => S.centeredRecord n ω t (S.wordOrbitTest F ((z.approx j).toReal))) atTop
      (𝓝 (S.centeredRecord n ω t (S.wordOrbitTest F z))) :=
  S.tendsto_centeredRecord_of_pointwise n (fun i => (S.wordOrbitTest_properties hF hB i).1)
    (fun i => (S.wordOrbitTest_properties hF hB i).2) (u := fun j => (z.approx j).toReal)
    (S.tendsto_refreshWordTest_approx (hF _) (hB _) _) ω ht

theorem wordOrbitRecord_eq_rational [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    S.wordOrbitRecord F k n ω t = ⨆ q : RationalWordOrbitIndex m k,
      |S.centeredRecord n ω t (S.wordOrbitTest F q.toReal)| := by
  let L (z : WordOrbitIndex m k) := |S.centeredRecord n ω t (S.wordOrbitTest F z)|
  have hb : BddAbove (range fun q : RationalWordOrbitIndex m k => L q.toReal) :=
    ⟨_,forall_mem_range.mpr fun q => S.orbitRecord_bound hF hB ω ht q.toReal⟩
  change (⨆ z, L z) = ⨆ q : RationalWordOrbitIndex m k, L q.toReal
  apply le_antisymm
  · apply ciSup_le
    intro z
    have hh : Tendsto (fun j => L ((z.approx j).toReal)) atTop (𝓝 (L z)) :=
      (S.tendsto_centeredRecord_wordOrbitApprox hF hB z ω ht).abs
    exact le_of_tendsto hh (Eventually.of_forall fun j => le_ciSup (f := fun q : RationalWordOrbitIndex m k =>
      L q.toReal) hb (z.approx j))
  · exact ciSup_le fun q => S.le_wordOrbitRecord hF hB ω ht q.toReal

/-- Joint Borel measurability on the physical clock interval and the actual row. -/
theorem measurable_wordOrbitRecord [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (H : ℝ) :
    Measurable (fun p : ClockInterval H × Noise M.toSamplerData n => S.wordOrbitRecord F k n p.2 p.1) := by
  have he (p : ClockInterval H × Noise M.toSamplerData n) := S.wordOrbitRecord_eq_rational hF hB k n p.2 p.1.2.1
  simp_rw [he]
  apply Measurable.iSup
  intro q
  have hm := (S.wordOrbitTest_properties hF hB q.toReal).1
  apply continuous_abs.measurable.comp
  exact S.measurable_centeredRecord_param n measurable_snd
    (measurable_subtype_coe.comp measurable_fst)
    (f := fun _ : ClockInterval H × Noise M.toSamplerData n => S.wordOrbitTest F q.toReal)
    (hf := hm.comp measurable_snd)

private theorem measurable_dense_time_sup {Ω T : Type*} [MeasurableSpace Ω]
    (f : Ω → T → ℝ) (s : ℕ → T) (hm : ∀ t, Measurable (fun ω => f ω t))
    (he : ∀ ω, (⨆ t, f ω t) = ⨆ j, f ω (s j)) :
    Measurable (fun ω => ⨆ t, f ω t) := by
  simp_rw [he]
  exact Measurable.iSup (fun j => hm (s j))

theorem measurable_wordOrbitRecord_time_sup [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord F k n ω t) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq (ClockInterval H)
  apply measurable_dense_time_sup (fun ω (t : ClockInterval H) => S.wordOrbitRecord F k n ω t) s
  · intro t
    change Measurable ((fun p : ClockInterval H × Noise M.toSamplerData n => S.wordOrbitRecord F k n p.2 p.1) ∘ Prod.mk t)
    exact (S.measurable_wordOrbitRecord hF hB k n H).comp (f := Prod.mk t) measurable_prodMk_left
  · exact fun ω => S.wordOrbitRecord_time_sup_eq hF hB k n ω hH s hs

/-- The same rational sequence recovers each source value on each physical run. -/
theorem tendsto_interpolatedSource_wordOrbitApprox (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) {k n : ℕ} (z : WordOrbitIndex m k) (ω : Noise M.toSamplerData n)
    (t : ℝ) :
    Tendsto (fun j => S.interpolatedSource n (S.wordOrbitTest F ((z.approx j).toReal)) ω t)
      atTop (𝓝 (S.interpolatedSource n (S.wordOrbitTest F z) ω t)) :=
  S.tendsto_interpolatedSource_of_pointwise _ (fun i => (S.wordOrbitTest_properties hF hB i).1)
    (fun i => (S.wordOrbitTest_properties hF hB i).2) (u := fun j => (z.approx j).toReal)
    (S.tendsto_refreshWordTest_approx (hF _) (hB _) _) ω t

/-- An everywhere pointwise determining subfamily recovers the source supremum
on every run, including the endpoint of the observed time interval. -/
theorem sourceSup_eq_of_pointwise (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {ι q : Type*} [Nonempty ι] [Nonempty q] {G : ι → Point d → ℝ}
    (hG : ∀ i, Measurable (G i)) (hb : ∀ i x, |G i x| ≤ 1)
    (r : q → ι) (happrox : ∀ i, ∃ u : ℕ → q, ∀ x,
      Tendsto (fun j => G (r (u j)) x) atTop (𝓝 (G i x))) (ω : Noise M.toSamplerData n) :
    (⨆ i, supError H (S.interpolatedSource n (G i)) ω) =
      ⨆ a, supError H (S.interpolatedSource n (G (r a))) ω := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let U i := supError H (S.interpolatedSource n (G i)) ω
  have hS i : U i ≤ 2 * Real.sqrt (population n) * (1+H) :=
    ciSup_le fun t => (S.abs_interpolatedSource_unit_le n ω t.2.1 (hb i)).trans (by gcongr; exact t.2.2)
  change (⨆ i, U i) = ⨆ a, U (r a)
  apply le_antisymm
  · apply ciSup_le
    intro i
    obtain ⟨u, hu⟩ := happrox i
    apply ciSup_le
    intro t
    apply le_of_tendsto (S.tendsto_interpolatedSource_of_pointwise n hG hb
      (u := fun j => r (u j)) hu ω t).abs
    exact Eventually.of_forall fun j => (S.le_source_sup_unit n ω t.2 (hb _)).trans
      (le_ciSup (f := fun a => U (r a)) ⟨_,forall_mem_range.mpr fun a => hS (r a)⟩ (u j))
  · exact ciSup_le fun a => le_ciSup (f := U) ⟨_,forall_mem_range.mpr hS⟩ (r a)

/-- Countable pointwise determination supplies the measurability used in G4.16. -/
theorem measurable_sourceSup_of_pointwise (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {ι q : Type*} [Nonempty ι] [Nonempty q] [Countable q] {G : ι → Point d → ℝ}
    (hG : ∀ i, Measurable (G i)) (hb : ∀ i x, |G i x| ≤ 1)
    (r : q → ι) (happrox : ∀ i, ∃ u : ℕ → q, ∀ x,
      Tendsto (fun j => G (r (u j)) x) atTop (𝓝 (G i x))) :
    Measurable (fun ω => ⨆ i, supError H (S.interpolatedSource n (G i)) ω) := by
  simp_rw [S.sourceSup_eq_of_pointwise n hH hG hb r happrox]
  exact Measurable.iSup fun a => S.measurable_interpolatedSource_sup n hH (hG (r a)) (hb (r a))

theorem wordOrbitSource_eq_rational [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    S.wordOrbitSource F k n H ω = ⨆ q : RationalWordOrbitIndex m k,
      supError H (S.interpolatedSource n (S.wordOrbitTest F q.toReal)) ω :=
  S.sourceSup_eq_of_pointwise n hH (fun i => (S.wordOrbitTest_properties hF hB i).1)
    (fun i => (S.wordOrbitTest_properties hF hB i).2) RationalWordOrbitIndex.toReal
    (fun z => ⟨z.approx,S.tendsto_refreshWordTest_approx (hF _) (hB _) _⟩) ω

theorem measurable_wordOrbitSource [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (S.wordOrbitSource F k n H) := by
  change Measurable fun ω => S.wordOrbitSource F k n H ω
  simp_rw [S.wordOrbitSource_eq_rational hF hB k n _ hH]
  exact Measurable.iSup fun q => S.measurable_interpolatedSource_sup n hH
    (S.wordOrbitTest_properties hF hB q.toReal).1 (S.wordOrbitTest_properties hF hB q.toReal).2

end NestedSampling.RefreshSchedule
