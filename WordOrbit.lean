module

public import WordApproximation
public import CenteredRecordRecursion
public import SourceRemainder
import Mathlib.Topology.Semicontinuity.Basic

/-! # The determining physical word orbits for the source and record, G3.37 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d m : ℕ}

abbrev WordOrbitIndex (m k : ℕ) := Fin m × {w : List WordOp // w.length ≤ k}
abbrev RationalWordOrbitIndex (m k : ℕ) := Fin m × {w : List RationalWordOp // w.length ≤ k}

instance (m k : ℕ) [NeZero m] : Nonempty (WordOrbitIndex m k) := ⟨0,[], Nat.zero_le k⟩
instance (m k : ℕ) [NeZero m] : Nonempty (RationalWordOrbitIndex m k) := ⟨0,[], Nat.zero_le k⟩

def wordOrbitTest (M : Model d) (F : Fin m → Point d → ℝ) {k : ℕ}
    (z : WordOrbitIndex m k) : Point d → ℝ := wordTest M (F z.1) z.2.val

def RationalWordOrbitIndex.toReal {k : ℕ} (q : RationalWordOrbitIndex m k) : WordOrbitIndex m k :=
  ⟨q.1,q.2.val.map RationalWordOp.toWordOp,by simpa using q.2.property⟩

def WordOrbitIndex.approx {k : ℕ} (z : WordOrbitIndex m k) (j : ℕ) : RationalWordOrbitIndex m k :=
  ⟨z.1,rationalWordApprox j z.2.val,by simpa [rationalWordApprox,encodeWord] using z.2.property⟩

/-- The actual supremum over every mixed word through depth k, at the observation time. -/
def wordOrbitRecord (M : Model d) (F : Fin m → Point d → ℝ) (k n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  ⨆ z : WordOrbitIndex m k, |centeredRecord M n ω t (wordOrbitTest M F z)|

/-- The source supremum includes every time, the partial terminal cell, and all real parameters. -/
def wordOrbitSource (M : Model d) (F : Fin m → Point d → ℝ) (k n : ℕ)
    (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ z : WordOrbitIndex m k, supError H (interpolatedSource M.toSamplerData n (wordOrbitTest M F z)) ω

variable (M : Model d) {F : Fin m → Point d → ℝ}

theorem wordOrbitTest_properties (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k : ℕ} (z : WordOrbitIndex m k) :
    Measurable (wordOrbitTest M F z) ∧ ∀ x, |wordOrbitTest M F z x| ≤ 1 :=
  wordTest_measurable_bound M (hF _) (hB _) _

private theorem orbitRecord_bound (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) (z : WordOrbitIndex m k) :
    |centeredRecord M n ω t (wordOrbitTest M F z)| ≤ 2 * Real.sqrt (population n) * (1+t) := by
  obtain ⟨hm,h⟩ := wordOrbitTest_properties M hF hB z
  simpa only [mul_one] using abs_centeredRecord_le M n ω ht hm h

theorem le_wordOrbitRecord (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) (z : WordOrbitIndex m k) :
    |centeredRecord M n ω t (wordOrbitTest M F z)| ≤ wordOrbitRecord M F k n ω t :=
  le_ciSup (f := fun z : WordOrbitIndex m k => |centeredRecord M n ω t (wordOrbitTest M F z)|)
    ⟨_,forall_mem_range.mpr (orbitRecord_bound M hF hB ω ht)⟩ z

/-- The G3.37 fixed-row envelope is independent of word depth. -/
theorem wordOrbitRecord_bounds [NeZero m] (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (k n : ℕ) (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) :
    wordOrbitRecord M F k n ω t ∈ Icc 0 (2*Real.sqrt (population n)*(1+H)) := by
  refine ⟨(abs_nonneg _).trans (le_wordOrbitRecord M hF hB ω ht.1 (Classical.arbitrary _)), ?_⟩
  exact ciSup_le fun z => (orbitRecord_bound M hF hB ω ht.1 z).trans (by gcongr; exact ht.2)

/-- Rational approximants converge at fixed time on each realized run, under the
actual empirical and deterministic finite measures. -/
theorem tendsto_centeredRecord_wordOrbitApprox (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) {k n : ℕ} (z : WordOrbitIndex m k) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun j => centeredRecord M n ω t (wordOrbitTest M F ((z.approx j).toReal))) atTop
      (𝓝 (centeredRecord M n ω t (wordOrbitTest M F z))) := by
  have h (μ : Measure (Point d)) [IsFiniteMeasure μ] :
      Tendsto (fun j => ∫ x, wordOrbitTest M F ((z.approx j).toReal) x ∂μ) atTop
        (𝓝 (∫ x, wordOrbitTest M F z x ∂μ)) :=
    tendsto_integral_rationalWordApprox M (hF _) (hB _) z.2.val μ
  have he (q : WordOrbitIndex m k) :
      (∫ x, wordOrbitTest M F q x ∂(recordMeasureAt M n ω t : Measure (Point d))) =
        recordAt M n ω t (wordOrbitTest M F q) := by
    obtain ⟨hm,hb⟩ := wordOrbitTest_properties M hF hB q
    exact integral_recordMeasureAt_bounded M n ω ht hm hb
  simpa only [centeredRecord,he,integral_fluidRecordLaw] using
    ((h (recordMeasureAt M n ω t)).sub (h (fluidRecordLaw M t))).const_mul (Real.sqrt (population n))

theorem wordOrbitRecord_eq_rational [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    wordOrbitRecord M F k n ω t = ⨆ q : RationalWordOrbitIndex m k,
      |centeredRecord M n ω t (wordOrbitTest M F q.toReal)| := by
  let L (z : WordOrbitIndex m k) := |centeredRecord M n ω t (wordOrbitTest M F z)|
  have hb : BddAbove (range fun q : RationalWordOrbitIndex m k => L q.toReal) :=
    ⟨_,forall_mem_range.mpr fun q => orbitRecord_bound M hF hB ω ht q.toReal⟩
  change (⨆ z, L z) = ⨆ q : RationalWordOrbitIndex m k, L q.toReal
  apply le_antisymm
  · apply ciSup_le
    intro z
    have hh : Tendsto (fun j => L ((z.approx j).toReal)) atTop (𝓝 (L z)) :=
      (tendsto_centeredRecord_wordOrbitApprox M hF hB z ω ht).abs
    exact le_of_tendsto hh (Eventually.of_forall fun j => le_ciSup (f := fun q : RationalWordOrbitIndex m k =>
      L q.toReal) hb (z.approx j))
  · exact ciSup_le fun q => le_wordOrbitRecord M hF hB ω ht q.toReal

/-- Joint Borel measurability on the physical clock interval and the actual row. -/
theorem measurable_wordOrbitRecord [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (H : ℝ) :
    Measurable (fun p : ClockInterval H × Noise M.toSamplerData n => wordOrbitRecord M F k n p.2 p.1) := by
  have he (p : ClockInterval H × Noise M.toSamplerData n) := wordOrbitRecord_eq_rational M hF hB k n p.2 p.1.2.1
  simp_rw [he]
  apply Measurable.iSup
  intro q
  have hm := (wordOrbitTest_properties M hF hB q.toReal).1
  apply continuous_abs.measurable.comp
  exact measurable_centeredRecord_param M n measurable_snd
    (measurable_subtype_coe.comp measurable_fst)
    (f := fun _ : ClockInterval H × Noise M.toSamplerData n => wordOrbitTest M F q.toReal)
    (hf := hm.comp measurable_snd)

/-- The actual single-test source is bounded uniformly over the full Borel unit ball. -/
theorem abs_interpolatedSource_unit_le (D : SamplerData d) (n : ℕ) (ω : Noise D n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |interpolatedSource D n f ω t| ≤ 2 * Real.sqrt (population n) * (1+t) := by
  let N := population n
  let k := completed n t
  let θ := N*t-k
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have hi : |liveMean D n ω 0 f| ≤ 1 := by
    change |(∑ i : Label n, f (ω.1 i)) / N| ≤ 1
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hf (ω.1 i))).trans_eq
      (by simp [N,population,Label]))
  have hp : |∫ x, f x ∂D.prior| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (f := f) (μ := D.prior) (C := 1) (ae_of_all _ hf)
  have hb (j) : |birthInnovation D n j f ω| ≤ 2 := by simpa using abs_birthInnovation_le D n j f hf ω
  have hsum : |birthNoiseSum D n f k ω| ≤ (k:ℝ)*2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hb j).trans_eq (by simp))
  have hnoise : |birthNoiseAt D n f t ω| ≤ 2*t := by
    change |(birthNoiseSum D n f k ω + θ * birthInnovation D n k f ω) / N| ≤ _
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


/-- Bounded pointwise convergence passes through the physical initial cloud and
each realized birth prediction, including the fractional last innovation. -/
theorem tendsto_interpolatedSource_of_pointwise (D : SamplerData d) (n : ℕ)
    {ι : Type*} {G : ι → Point d → ℝ} (hG : ∀ i, Measurable (G i))
    {B : ℝ} (hb : ∀ i x, |G i x| ≤ B) {u : ℕ → ι} {z : ι}
    (hp : ∀ x, Tendsto (fun j => G (u j) x) atTop (𝓝 (G z x))) (ω : Noise D n) (t : ℝ) :
    Tendsto (fun j => interpolatedSource D n (G (u j)) ω t) atTop
      (𝓝 (interpolatedSource D n (G z) ω t)) := by
  have h (μ : Measure (Point d)) [IsFiniteMeasure μ] :
      Tendsto (fun j => ∫ x, G (u j) x ∂μ) atTop (𝓝 (∫ x, G z x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B) (fun j => (hG _).aestronglyMeasurable)
      (integrable_const _) (fun j => ae_of_all μ (hb (u j))) (ae_of_all μ hp)
  have hpred (i : ℕ) : Tendsto (fun j => survivorBirthMean D (live D n ω i) (ω.2 i).1 (G (u j)))
      atTop (𝓝 (survivorBirthMean D (live D n ω i) (ω.2 i).1 (G z))) := by
    let := isFiniteMeasure_survivorBirthMeasure D n i ω
    have he (q : ι) := integral_survivorBirthMeasure D n i ω (hG q) (hb q)
    simpa only [he] using h (survivorBirthMeasure D n i ω)
  have hI (i : ℕ) : Tendsto (fun j => birthInnovation D n i (G (u j)) ω) atTop
      (𝓝 (birthInnovation D n i (G z) ω)) := (hp _).sub (hpred i)
  have hS (i : ℕ) : Tendsto (fun j => birthNoiseSum D n (G (u j)) i ω) atTop
      (𝓝 (birthNoiseSum D n (G z) i ω)) := tendsto_finsetSum _ fun i _ => hI i
  have hinit : Tendsto (fun j => liveMean D n ω 0 (G (u j))) atTop (𝓝 (liveMean D n ω 0 (G z))) :=
    (tendsto_finsetSum Finset.univ fun i _ => hp (ω.1 i)).div_const _
  exact (((hinit.sub (h D.prior)).const_mul _).add
    ((((hS (completed n t)).add ((hI (completed n t)).const_mul _)).div_const _).const_mul _))

/-- The same rational sequence recovers each source value on each physical run. -/
theorem tendsto_interpolatedSource_wordOrbitApprox (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) {k n : ℕ} (z : WordOrbitIndex m k) (ω : Noise M.toSamplerData n)
    (t : ℝ) :
    Tendsto (fun j => interpolatedSource M.toSamplerData n (wordOrbitTest M F ((z.approx j).toReal)) ω t)
      atTop (𝓝 (interpolatedSource M.toSamplerData n (wordOrbitTest M F z) ω t)) :=
  tendsto_interpolatedSource_of_pointwise _ _ (fun i => (wordOrbitTest_properties M hF hB i).1)
    (fun i => (wordOrbitTest_properties M hF hB i).2) (u := fun j => (z.approx j).toReal)
    (tendsto_rationalWordApprox M (hF _) (hB _) _) ω t

private theorem orbitSource_bound (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) (z : WordOrbitIndex m k) :
    supError H (interpolatedSource M.toSamplerData n (wordOrbitTest M F z)) ω ≤
      2*Real.sqrt (population n)*(1+H) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  exact ciSup_le fun t => (abs_interpolatedSource_unit_le _ n ω t.2.1 (wordOrbitTest_properties M hF hB z).2).trans
    (by gcongr; exact t.2.2)

theorem le_wordOrbitSource (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    {k n : ℕ} (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) (z : WordOrbitIndex m k) :
    supError H (interpolatedSource M.toSamplerData n (wordOrbitTest M F z)) ω ≤ wordOrbitSource M F k n H ω :=
  le_ciSup (f := fun z : WordOrbitIndex m k => supError H
    (interpolatedSource M.toSamplerData n (wordOrbitTest M F z)) ω)
    ⟨_,forall_mem_range.mpr (orbitSource_bound M hF hB ω hH)⟩ z

theorem le_source_sup_unit (D : SamplerData d) (n : ℕ) (ω : Noise D n) {H t : ℝ}
    (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hB : ∀ x, |f x| ≤ 1) :
    |interpolatedSource D n f ω t| ≤ supError H (interpolatedSource D n f) ω := by
  apply le_ciSup (f := fun u : ClockInterval H => |interpolatedSource D n f ω u|) _ (⟨t,ht⟩ : ClockInterval H)
  exact ⟨2*Real.sqrt (population n)*(1+H),forall_mem_range.mpr fun s =>
    (abs_interpolatedSource_unit_le _ n ω s.2.1 hB).trans (by gcongr; exact s.2.2)⟩

theorem wordOrbitSource_bounds [NeZero m] (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (k n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    wordOrbitSource M F k n H ω ∈ Icc 0 (2*Real.sqrt (population n)*(1+H)) := by
  let z := Classical.arbitrary (WordOrbitIndex m k)
  exact ⟨(abs_nonneg _).trans ((le_source_sup_unit _ n ω ⟨le_rfl,hH⟩ (wordOrbitTest_properties M hF hB z).2).trans
    (le_wordOrbitSource M hF hB ω hH z)),ciSup_le (orbitSource_bound M hF hB ω hH)⟩

/-- An everywhere pointwise determining subfamily recovers the source supremum
on every run, including the endpoint of the observed time interval. -/
theorem sourceSup_eq_of_pointwise (D : SamplerData d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {ι q : Type*} [Nonempty ι] [Nonempty q] {G : ι → Point d → ℝ}
    (hG : ∀ i, Measurable (G i)) (hb : ∀ i x, |G i x| ≤ 1)
    (r : q → ι) (happrox : ∀ i, ∃ u : ℕ → q, ∀ x,
      Tendsto (fun j => G (r (u j)) x) atTop (𝓝 (G i x))) (ω : Noise D n) :
    (⨆ i, supError H (interpolatedSource D n (G i)) ω) =
      ⨆ a, supError H (interpolatedSource D n (G (r a))) ω := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let S i := supError H (interpolatedSource D n (G i)) ω
  have hS i : S i ≤ 2 * Real.sqrt (population n) * (1+H) :=
    ciSup_le fun t => (abs_interpolatedSource_unit_le D n ω t.2.1 (hb i)).trans (by gcongr; exact t.2.2)
  change (⨆ i, S i) = ⨆ a, S (r a)
  apply le_antisymm
  · apply ciSup_le
    intro i
    obtain ⟨u, hu⟩ := happrox i
    apply ciSup_le
    intro t
    apply le_of_tendsto (tendsto_interpolatedSource_of_pointwise D n hG hb
      (u := fun j => r (u j)) hu ω t).abs
    exact Eventually.of_forall fun j => (le_source_sup_unit D n ω t.2 (hb _)).trans
      (le_ciSup (f := fun a => S (r a)) ⟨_,forall_mem_range.mpr fun a => hS (r a)⟩ (u j))
  · exact ciSup_le fun a => le_ciSup (f := S) ⟨_,forall_mem_range.mpr hS⟩ (r a)

/-- Countable pointwise determination supplies the measurability used in G4.16. -/
theorem measurable_sourceSup_of_pointwise (D : SamplerData d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {ι q : Type*} [Nonempty ι] [Nonempty q] [Countable q] {G : ι → Point d → ℝ}
    (hG : ∀ i, Measurable (G i)) (hb : ∀ i x, |G i x| ≤ 1)
    (r : q → ι) (happrox : ∀ i, ∃ u : ℕ → q, ∀ x,
      Tendsto (fun j => G (r (u j)) x) atTop (𝓝 (G i x))) :
    Measurable (fun ω => ⨆ i, supError H (interpolatedSource D n (G i)) ω) := by
  simp_rw [sourceSup_eq_of_pointwise D n hH hG hb r happrox]
  exact Measurable.iSup fun a => measurable_interpolatedSource_sup D n hH (hG (r a)) (hb (r a))

theorem wordOrbitSource_eq_rational [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    wordOrbitSource M F k n H ω = ⨆ q : RationalWordOrbitIndex m k,
      supError H (interpolatedSource M.toSamplerData n (wordOrbitTest M F q.toReal)) ω :=
  sourceSup_eq_of_pointwise _ n hH (fun i => (wordOrbitTest_properties M hF hB i).1)
    (fun i => (wordOrbitTest_properties M hF hB i).2) RationalWordOrbitIndex.toReal
    (fun z => ⟨z.approx,tendsto_rationalWordApprox M (hF _) (hB _) _⟩) ω

theorem measurable_wordOrbitSource [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (wordOrbitSource M F k n H) := by
  change Measurable fun ω => wordOrbitSource M F k n H ω
  simp_rw [wordOrbitSource_eq_rational M hF hB k n _ hH]
  exact Measurable.iSup fun q => measurable_interpolatedSource_sup _ n hH
    (wordOrbitTest_properties M hF hB q.toReal).1 (wordOrbitTest_properties M hF hB q.toReal).2

/-- Continuity of one bounded Borel coordinate in time holds on every run. -/
theorem continuous_centeredRecord_bounded (n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ}
    (hH : 0 ≤ H) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Continuous (fun t : ClockInterval H => centeredRecord M n ω t f) := by
  have hr : LipschitzWith B.toNNReal (fun t : ClockInterval H => recordAt M n ω t f) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [Real.dist_eq, Subtype.dist_eq]
    rcases le_total (t:ℝ) s with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      simpa [max_eq_left ((abs_nonneg _).trans (hB 0))] using abs_recordAt_sub_le M n ω t.2.1 h hB
    · rw [abs_sub_comm ((s:ℝ)) t, abs_sub_comm (recordAt M n ω s f), abs_of_nonneg (sub_nonneg.mpr h)]
      simpa [max_eq_left ((abs_nonneg _).trans (hB 0))] using abs_recordAt_sub_le M n ω s.2.1 h hB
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
    Continuous (fun t : ClockInterval H => centeredRecord M n ω t f) :=
  continuous_centeredRecord_bounded M n ω hH hf hB

theorem lowerSemicontinuous_wordOrbitRecord [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    LowerSemicontinuous (fun t : ClockInterval H => wordOrbitRecord M F k n ω t) := by
  exact lowerSemicontinuous_ciSup
    (fun t => ⟨_,forall_mem_range.mpr (orbitRecord_bound M hF hB ω t.2.1)⟩)
    (fun z => (continuous_centeredRecord_unit M n ω hH (wordOrbitTest_properties M hF hB z).1
      (wordOrbitTest_properties M hF hB z).2).abs.lowerSemicontinuous)

/-- The maximum-in-time record error is determined by any dense clock sequence,
including when the horizon consists of a single time. -/
theorem wordOrbitRecord_time_sup_eq [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (ω : Noise M.toSamplerData n)
    {H : ℝ} (hH : 0 ≤ H) (s : ℕ → ClockInterval H) (hs : DenseRange s) :
    (⨆ t : ClockInterval H, wordOrbitRecord M F k n ω t) =
      ⨆ j, wordOrbitRecord M F k n ω (s j) := by
  let L := fun t : ClockInterval H => wordOrbitRecord M F k n ω t
  let b := ⨆ j, L (s j)
  have h (t : ClockInterval H) := (wordOrbitRecord_bounds M hF hB k n ω t.2).2
  have hb : BddAbove (range (fun j => L (s j))) := ⟨_,forall_mem_range.mpr (fun j => h (s j))⟩
  let : Nonempty (ClockInterval H) := ⟨s 0⟩
  change (⨆ t, L t) = b
  apply le_antisymm
  · apply ciSup_le
    intro t
    exact hs.induction_on (p := fun t => L t ≤ b) t
      ((lowerSemicontinuous_wordOrbitRecord M hF hB k n ω hH).isClosed_preimage b)
      (fun j => le_ciSup (f := fun j => L (s j)) hb j)
  · exact ciSup_le fun j => le_ciSup (f := L) ⟨_,forall_mem_range.mpr h⟩ (s j)

private theorem measurable_dense_time_sup {Ω T : Type*} [MeasurableSpace Ω]
    (f : Ω → T → ℝ) (s : ℕ → T) (hm : ∀ t, Measurable (fun ω => f ω t))
    (he : ∀ ω, (⨆ t, f ω t) = ⨆ j, f ω (s j)) :
    Measurable (fun ω => ⨆ t, f ω t) := by
  simp_rw [he]
  exact Measurable.iSup (fun j => hm (s j))

theorem measurable_wordOrbitRecord_time_sup [NeZero m] (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F k n ω t) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq (ClockInterval H)
  apply measurable_dense_time_sup (fun ω (t : ClockInterval H) => wordOrbitRecord M F k n ω t) s
  · intro t
    change Measurable ((fun p : ClockInterval H × Noise M.toSamplerData n => wordOrbitRecord M F k n p.2 p.1) ∘ Prod.mk t)
    exact (measurable_wordOrbitRecord M hF hB k n H).comp (f := Prod.mk t) measurable_prodMk_left
  · exact fun ω => wordOrbitRecord_time_sup_eq M hF hB k n ω hH s hs

end NestedSampling
