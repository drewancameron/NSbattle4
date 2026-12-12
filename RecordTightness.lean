module

public import RecordDomination
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Compact containment and time regularity of the historical records -/

@[expose] public section

noncomputable section
open MeasureTheory Set BoundedContinuousFunction
open Filter
open scoped ENNReal NNReal Topology

namespace NestedSampling
variable {d : ℕ}

theorem recordMean_nonneg (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) {f : Point d → ℝ} (hf : 0 ≤ f) : 0 ≤ recordMean M n ω k f := by
  unfold recordMean liveMean population
  exact add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => hf _) (by positivity))
    (div_nonneg (Finset.sum_nonneg fun _ _ => hf _) (by positivity))

theorem monotone_recordMean (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : 0 ≤ f) : Monotone (fun k => recordMean M n ω k f) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [recordMean_succ]
  exact le_add_of_nonneg_right (div_nonneg (hf _) (by unfold population; positivity))

/-- One probability estimate covers every completed event, including the last birth
needed for interpolation at the horizon. -/
theorem recordMean_horizon_tail (M : Model d) (n : ℕ) {H a : ℝ} (hH : 0 ≤ H)
    (ha : 0 < a) {s : Set (Point d)} (hs : MeasurableSet s) :
    (runLaw M.toSamplerData n).real {ω | ∃ k ≤ ⌈population n * H⌉₊,
      a ≤ recordMean M n ω k (s.indicator 1)} ≤
      Real.exp ((2 : ℝ)^M.T * (2*H+1)) * M.prior.real s / a := by
  let J := ⌈population n * H⌉₊
  let f : Point d → ℝ := s.indicator 1
  have hp : 0 ≤ f := Set.indicator_nonneg (fun x _ => zero_le_one)
  have hf : Measurable f := measurable_one.indicator hs
  have hb (x : Point d) : |f x| ≤ 1 := by
    by_cases hx : x ∈ s <;> simp [f, hx]
  have heq : {ω | ∃ k ≤ J, a ≤ recordMean M n ω k f} =
      {ω | a ≤ recordMean M n ω J f} :=
    Set.ext fun ω => ⟨fun ⟨k, hk, h⟩ => h.trans (monotone_recordMean M n ω hp hk),
      fun h => ⟨J, le_rfl, h⟩⟩
  change (runLaw M.toSamplerData n).real {ω | ∃ k ≤ J, a ≤ recordMean M n ω k f} ≤ _
  rw [heq, le_div_iff₀ ha, mul_comm]
  refine (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => recordMean_nonneg M n ω J hp)
    (integrable_recordMean M n J hf hb) a).trans ?_
  simpa only [f, integral_indicator_one hs] using
    integral_recordMean_le_horizon M n J hH le_rfl hf hp hb

/-- A single physical compact set contains all but mass a of the historical records,
simultaneously over the event grid, with failure probability less than ε in every row. -/
theorem recordMean_compact_containment (M : Model d) {H a ε : ℝ} (hH : 0 ≤ H)
    (ha : 0 < a) (hε : 0 < ε) :
    ∃ K : Set (Point d), IsCompact K ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω | ∃ k ≤ ⌈population n * H⌉₊,
        a ≤ recordMean M n ω k (Kᶜ.indicator 1)} < ε := by
  let A := Real.exp ((2 : ℝ)^M.T * (2*H+1))
  have hA : 0 < A := Real.exp_pos _
  have hδ : 0 < ε * a / A := by positivity
  obtain ⟨K, _, hK, htail⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top M.prior _) (ENNReal.ofReal_pos.mpr hδ).ne'
  have hμ : M.prior.real Kᶜ < ε * a / A := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hδ.le]
    apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
    simpa only [compl_eq_univ_sdiff] using htail
  refine ⟨K, hK, fun n => (recordMean_horizon_tail M n hH ha hK.measurableSet.compl).trans_lt ?_⟩
  exact (div_lt_iff₀ ha).mpr (by simpa only [A, mul_comm] using (lt_div_iff₀ hA).mp hμ)

private theorem recordAt_eq (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) :
    recordAt M n ω t f = recordMean M n ω (completed n t) f +
      (population n * t - completed n t) * f (birth M.toSamplerData n ω (completed n t + 1)) /
        population n := by
  dsimp only [recordAt]
  split_ifs with h
  · simp [h]
  · rfl

private theorem recordAt_le_next (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) {f : Point d → ℝ} (hf : 0 ≤ f) :
    recordAt M n ω t f ≤ recordMean M n ω (completed n t + 1) f := by
  rw [recordAt_eq, recordMean_succ]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by unfold population; positivity)
  simpa only [one_mul, completed] using mul_le_mul_of_nonneg_right
    (Nat.self_sub_floor_lt_one (population n * t)).le (hf (birth _ _ ω (completed n t + 1)))

/-- Monotonicity in physical time, including partial event cells. -/
theorem recordAt_mono_time (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : Point d → ℝ} (hf : 0 ≤ f) :
    recordAt M n ω s f ≤ recordAt M n ω t f := by
  have hN : 0 ≤ population n := by unfold population; positivity
  have hm : completed n s ≤ completed n t := Nat.floor_mono (mul_le_mul_of_nonneg_left hst hN)
  rcases hm.eq_or_lt with he | hl
  · rw [recordAt_eq, recordAt_eq, he]
    gcongr
    exact hf _
  · refine (recordAt_le_next M n ω s hf).trans
      ((monotone_recordMean M n ω hf (Nat.succ_le_of_lt hl)).trans ?_)
    rw [recordAt_eq]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg
      (sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN (hs.trans hst)))) (hf _)) hN)

private theorem recordAt_le_ceiling (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} (hf : 0 ≤ f) :
    recordAt M n ω t f ≤ recordMean M n ω ⌈population n * t⌉₊ f := by
  have ht' : 0 ≤ population n * t := mul_nonneg (by unfold population; positivity) ht
  by_cases he : population n * t - completed n t = 0
  · rw [recordAt_eq, he, zero_mul, zero_div, add_zero]
    exact monotone_recordMean M n ω hf (Nat.floor_le_ceil _)
  · apply (recordAt_le_next M n ω t hf).trans (monotone_recordMean M n ω hf ?_)
    apply Nat.add_one_le_ceil_iff.mpr
    exact lt_of_le_of_ne (Nat.floor_le ht') (fun h => he (sub_eq_zero.mpr h.symm))

/-- Compact containment for the actual interpolated record observable through H.
The endpoint can lie strictly inside an event cell. -/
theorem recordAt_compact_containment (M : Model d) {H a ε : ℝ} (hH : 0 ≤ H)
    (ha : 0 < a) (hε : 0 < ε) :
    ∃ K : Set (Point d), IsCompact K ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω | ∃ t ∈ Icc 0 H,
        a ≤ recordAt M n ω t (Kᶜ.indicator 1)} < ε := by
  obtain ⟨K, hK, h⟩ := recordMean_compact_containment M hH ha hε
  refine ⟨K, hK, fun n => (measureReal_mono ?_).trans_lt (h n)⟩
  rintro ω ⟨t, ht, hb⟩
  have hp : 0 ≤ Kᶜ.indicator (1 : Point d → ℝ) := Set.indicator_nonneg fun _ _ => zero_le_one
  exact ⟨_, le_rfl, (hb.trans (recordAt_mono_time M n ω ht.1 ht.2 hp)).trans
    (recordAt_le_ceiling M n ω hH hp)⟩

private theorem recordAt_sub (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f g : Point d → ℝ) :
    recordAt M n ω t (fun x => f x - g x) = recordAt M n ω t f - recordAt M n ω t g := by
  simp only [recordAt_eq, recordMean, liveMean, Finset.sum_sub_distrib, sub_div, mul_sub]
  ring

theorem recordAt_const (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t C : ℝ) : recordAt M n ω t (fun _ => C) = (1+t)*C := by
  have hN : population n ≠ 0 := by unfold population; positivity
  simp only [recordAt_eq, recordMean, liveMean, Finset.sum_const, Finset.card_univ,
    Finset.card_range, Label, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
  unfold population at *
  field_simp
  ring

/-- A bounded test with sup norm at most C has an interpolated record path with
time Lipschitz constant C, independently of the row and the sampler randomness. -/
theorem abs_recordAt_sub_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {s t C : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : Point d → ℝ} (hb : ∀ x, |f x| ≤ C) :
    |recordAt M n ω t f - recordAt M n ω s f| ≤ C * (t-s) := by
  have hhi := recordAt_mono_time M n ω hs hst
    (f := fun x => C - f x) (fun x => sub_nonneg.mpr (abs_le.mp (hb x)).2)
  have hlo := recordAt_mono_time M n ω hs hst
    (f := fun x => f x - (-C)) (fun x => sub_nonneg.mpr (abs_le.mp (hb x)).1)
  rw [recordAt_sub, recordAt_sub, recordAt_const, recordAt_const] at hhi hlo
  apply abs_le.mpr
  constructor <;> linarith

def siteMeasure (x : Point d) : FiniteMeasure (Point d) :=
  ⟨Measure.dirac x, inferInstance⟩

private theorem sum_siteMeasure_apply {ι : Type*} (I : Finset ι) (X : ι → Point d)
    (s : Set (Point d)) :
    (((∑ i ∈ I, siteMeasure (X i)) s : ℝ≥0) : ℝ) =
      ∑ i ∈ I, s.indicator (1 : Point d → ℝ) (X i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi, FiniteMeasure.coeFn_add, Pi.add_apply, NNReal.coe_add, ih]
    congr 1
    by_cases hx : X i ∈ s <;> simp [siteMeasure, Measure.dirac_apply, hx]

/-- The historical finite measure at physical time t. Every initial slot and completed
birth carries weight 1/N, and the next birth carries the fractional cell weight. -/
def recordMeasureAt (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) : FiniteMeasure (Point d) :=
  let k := completed n t
  ((population n)⁻¹).toNNReal • ((∑ i : Label n, siteMeasure (ω.1 i)) +
    (∑ i ∈ Finset.range k, siteMeasure (birth M.toSamplerData n ω (i+1))) +
    (population n * t - k).toNNReal • siteMeasure (birth M.toSamplerData n ω (k+1)))

theorem recordMeasureAt_apply (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) (s : Set (Point d)) :
    ((recordMeasureAt M n ω t s : ℝ≥0) : ℝ) = recordAt M n ω t (s.indicator 1) := by
  classical
  have hN : 0 < population n := by unfold population; positivity
  have hθ : 0 ≤ population n * t - completed n t :=
    sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have hδ (x : Point d) : ((siteMeasure x s : ℝ≥0) : ℝ) = s.indicator (1 : Point d → ℝ) x := by
    by_cases hx : x ∈ s <;> simp [siteMeasure, Measure.dirac_apply, hx]
  simp only [recordMeasureAt, FiniteMeasure.smul_apply, FiniteMeasure.coeFn_add, Pi.add_apply,
    smul_eq_mul, NNReal.coe_mul, NNReal.coe_add, Real.coe_toNNReal _ (inv_nonneg.mpr hN.le),
    Real.coe_toNNReal _ hθ, sum_siteMeasure_apply, hδ, recordAt_eq, recordMean, liveMean, live]
  unfold population
  ring

/-- Uniform compact containment in the weak topology on finite physical measures.
One compact set of measures works for all rows and the entire interpolated path. -/
theorem recordMeasureAt_compact_containment (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ S : Set (FiniteMeasure (Point d)), IsCompact S ∧ ∀ n,
      runLaw M.toSamplerData n {ω | ∃ t ∈ Icc 0 H, recordMeasureAt M n ω t ∉ S} < ε := by
  obtain ⟨u, -, hu, hlim⟩ :
      ∃ u : ℕ → ℝ≥0, StrictAnti u ∧ (∀ j, 0 < u j) ∧ Tendsto u atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto 0
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  choose K hK hfail using fun j =>
    recordAt_compact_containment M hH (NNReal.coe_pos.mpr (hu j)) (NNReal.coe_pos.mpr (hδ j))
  let A : ℝ≥0 := ⟨1 + H, by linarith⟩
  let S := {μ : FiniteMeasure (Point d) | μ.mass ≤ A ∧ ∀ j, μ (K j)ᶜ ≤ u j}
  refine ⟨S, isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le A hlim hK
    (Or.inl inferInstance), fun n => ?_⟩
  let E (j : ℕ) := {ω : Noise M.toSamplerData n | ∃ t ∈ Icc 0 H,
    (u j : ℝ) ≤ recordAt M n ω t ((K j)ᶜ.indicator 1)}
  have hE (j : ℕ) : runLaw M.toSamplerData n (E j) ≤ δ j := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp
    exact (hfail j n).le
  refine (measure_mono (t := ⋃ j, E j) ?_).trans_lt
    ((measure_iUnion_le E).trans_lt ((ENNReal.tsum_le_tsum hE).trans_lt hsum))
  rintro ω ⟨t, ht, hout⟩
  by_contra h
  apply hout
  constructor
  · change recordMeasureAt M n ω t univ ≤ A
    apply NNReal.coe_le_coe.mp
    rw [recordMeasureAt_apply M n ω ht.1, indicator_univ]
    change recordAt M n ω t (fun _ => 1) ≤ 1 + H
    rw [recordAt_const]
    linarith [ht.2]
  · intro j
    have hj : ω ∉ E j := fun hw => h (mem_iUnion.mpr ⟨j, hw⟩)
    apply NNReal.coe_le_coe.mp
    rw [recordMeasureAt_apply M n ω ht.1]
    exact (lt_of_not_ge (fun hb => hj ⟨t, ht, hb⟩)).le

theorem measurable_recordAt (M : Model d) (n : ℕ) (t : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω => recordAt M n ω t f) := by
  simp only [recordAt_eq, recordMean, liveMean, live]
  have hinit (i : Label n) : Measurable (fun ω : Noise M.toSamplerData n => f (ω.1 i)) :=
    hf.comp ((measurable_pi_apply i).comp measurable_fst)
  have hbirth (i : ℕ) := hf.comp (measurable_birth M.toSamplerData n i)
  exact (((Finset.measurable_sum _ fun i _ => hinit i).div_const _).add
    ((Finset.measurable_sum _ fun i _ => hbirth (i+1)).div_const _)).add
      ((measurable_const.mul (hbirth _)).div_const _)

/-- A threshold excursion of a nonnegative test is measurable even when the
supremum ranges over the entire uncountable time interval. -/
theorem measurableSet_recordAt_horizon_tail (M : Model d) (n : ℕ) {H : ℝ}
    (hH : 0 ≤ H) (a : ℝ) {f : Point d → ℝ} (hf : Measurable f) (hp : 0 ≤ f) :
    MeasurableSet {ω | ∃ t ∈ Icc 0 H, a ≤ recordAt M n ω t f} := by
  have heq : {ω | ∃ t ∈ Icc 0 H, a ≤ recordAt M n ω t f} = {ω | a ≤ recordAt M n ω H f} :=
    Set.ext fun ω => ⟨fun ⟨t, ht, ha⟩ => ha.trans (recordAt_mono_time M n ω ht.1 ht.2 hp),
      fun ha => ⟨H, ⟨hH, le_rfl⟩, ha⟩⟩
  rw [heq]
  exact measurableSet_le measurable_const (measurable_recordAt M n H hf)

theorem integral_recordMeasureAt_bounded (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ x, f x ∂(recordMeasureAt M n ω t : Measure (Point d))) = recordAt M n ω t f := by
  have hN : 0 < population n := by unfold population; positivity
  have hθ : 0 ≤ population n * t - completed n t :=
    sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  let V (μ : FiniteMeasure (Point d)) := ∫ x, f x ∂(μ : Measure (Point d))
  have hint (μ : FiniteMeasure (Point d)) : Integrable f (μ : Measure _) :=
    .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hadd (μ ν : FiniteMeasure (Point d)) : V (μ + ν) = V μ + V ν :=
    integral_add_measure (hint _) (hint _)
  have hsum {ι : Type} (I : Finset ι) (X : ι → Point d) :
      V (∑ i ∈ I, siteMeasure (X i)) = ∑ i ∈ I, f (X i) := by
    classical
    induction I using Finset.induction_on with
    | empty => simp [V]
    | insert i I hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]
      exact congrArg (· + _) (integral_dirac f (X i))
  have hsmul (c : ℝ≥0) (μ : FiniteMeasure (Point d)) : V (c • μ) = (c : ℝ) * V μ :=
    integral_smul_nnreal_measure _ _
  have hsite (x : Point d) : V (siteMeasure x) = f x := integral_dirac _ _
  change V (recordMeasureAt M n ω t) = _
  simp only [recordMeasureAt, hsmul, hadd, hsum, hsite,
    Real.coe_toNNReal _ (inv_nonneg.mpr hN.le), Real.coe_toNNReal _ hθ,
    recordAt_eq, recordMean, liveMean, live]
  unfold population
  ring

theorem integral_recordMeasureAt (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) (f : Point d →ᵇ ℝ) :
    (∫ x, f x ∂(recordMeasureAt M n ω t : Measure (Point d))) = recordAt M n ω t f :=
  integral_recordMeasureAt_bounded M n ω ht f.continuous.measurable (fun x => f.norm_coe_le_norm x)

theorem lipschitz_record_integral (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (H : ℝ) (f : Point d →ᵇ ℝ) : LipschitzWith ‖f‖₊ (fun t : Icc 0 H =>
      ∫ x, f x ∂(recordMeasureAt M n ω t : Measure (Point d))) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h (a b : Icc 0 H) (hab : (a : ℝ) ≤ b) :
      |recordAt M n ω b f - recordAt M n ω a f| ≤ ‖f‖ * |(b : ℝ) - a| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact abs_recordAt_sub_le M n ω a.2.1 hab (fun x => by simpa using f.norm_coe_le_norm x)
  simp only [integral_recordMeasureAt M n ω s.2.1, integral_recordMeasureAt M n ω t.2.1,
    Real.dist_eq, Subtype.dist_eq, coe_nnnorm]
  rcases le_total (t : ℝ) s with hts | hst
  · exact h t s hts
  · simpa only [abs_sub_comm] using h s t hst

/-- The manuscript's interpolated records as a weakly continuous finite-measure path. -/
def recordMeasurePath (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (H : ℝ) :
    C(Icc 0 H, FiniteMeasure (Point d)) :=
  ⟨fun t => recordMeasureAt M n ω t, FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
    fun f => (lipschitz_record_integral M n ω H f).continuous⟩

/-- Tightness estimate on the compact-open continuous-path space itself. The
compact set imposes the testwise time modulus and weak compact containment. -/
theorem recordMeasurePath_compact_containment (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ P : Set C(Icc 0 H, FiniteMeasure (Point d)), IsCompact P ∧ ∀ n,
      runLaw M.toSamplerData n {ω | recordMeasurePath M n ω H ∉ P} < ε := by
  obtain ⟨S, hS, hfail⟩ := recordMeasureAt_compact_containment M hH hε
  let F := Icc 0 H → FiniteMeasure (Point d)
  let V (f : Point d →ᵇ ℝ) (μ : FiniteMeasure (Point d)) := ∫ x, f x ∂μ
  have hV (f : Point d →ᵇ ℝ) : Continuous (V f) :=
    FiniteMeasure.continuous_integral_boundedContinuousFunction f
  let A : Set F := {p | (∀ t, p t ∈ S) ∧ ∀ (f : Point d →ᵇ ℝ) (s t : Icc 0 H),
    dist (V f (p s)) (V f (p t)) ≤ ‖f‖ * dist s t}
  have hclosed : IsClosed {p : F | ∀ (f : Point d →ᵇ ℝ) (s t : Icc 0 H),
      dist (V f (p s)) (V f (p t)) ≤ ‖f‖ * dist s t} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun s =>
      isClosed_iInter fun t => isClosed_le
        (((hV f).comp (continuous_apply s)).dist ((hV f).comp (continuous_apply t))) continuous_const
  have hA : IsCompact A := (isCompact_pi_infinite fun _ => hS).inter_right hclosed
  have hev : Continuous (fun z : A × Icc 0 H => z.1.val z.2) := by
    apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
    intro f
    apply continuous_prod_of_continuous_lipschitzWith' _ ‖f‖₊
    · exact fun a => LipschitzWith.of_dist_le_mul (a.prop.2 f)
    · exact fun t => (hV f).comp ((continuous_apply t).comp continuous_subtype_val)
  let lift : C(A, C(Icc 0 H, FiniteMeasure (Point d))) := ContinuousMap.curry ⟨_, hev⟩
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  refine ⟨range lift, isCompact_range lift.continuous, fun n => (measure_mono ?_).trans_lt (hfail n)⟩
  intro ω hout
  by_contra! h
  apply hout
  have hpath : (fun t : Icc 0 H => recordMeasureAt M n ω t) ∈ A :=
    ⟨fun t => by_contra (fun ht => h ⟨t, t.2, ht⟩), fun f => (lipschitz_record_integral M n ω H f).dist_le_mul⟩
  exact ⟨⟨_, hpath⟩, rfl⟩

/-- The path map is Borel measurable. Give the noise space temporarily the topology
induced by its countably many measurable site coordinates. For this topology each
fixed-time evaluation against a bounded continuous test is continuous in the sites,
and the uniform time modulus gives joint continuity. -/
theorem measurable_recordMeasurePath (M : Model d) (n : ℕ) (H : ℝ) :
    Measurable (fun ω => recordMeasurePath M n ω H) := by
  let Ω := Noise M.toSamplerData n
  let X := (Label n → Point d) × (ℕ → Point d)
  let sites (ω : Ω) : X := (ω.1, fun k => birth M.toSamplerData n ω k)
  have hm : Measurable sites :=
    measurable_fst.prodMk (Measurable.of_eval (measurable_birth M.toSamplerData n))
  let : TopologicalSpace Ω := TopologicalSpace.induced sites inferInstance
  have : OpensMeasurableSpace Ω := by
    constructor
    rw [borel_comap, ← BorelSpace.measurable_eq (α := X)]
    exact measurable_iff_comap_le.mp hm
  have hc : Continuous sites := continuous_induced_dom
  have hinit (i : Label n) : Continuous (fun ω : Ω => ω.1 i) :=
    (continuous_apply i).comp hc.fst
  have hbirth (j : ℕ) : Continuous (fun ω : Ω => birth M.toSamplerData n ω j) :=
    (continuous_apply j).comp hc.snd
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  apply continuous_prod_of_continuous_lipschitzWith' _ ‖f‖₊
  · exact fun ω => lipschitz_record_integral M n ω H f
  · intro t
    change Continuous (fun ω : Ω => ∫ x, f x ∂(recordMeasureAt M n ω t : Measure (Point d)))
    simp only [integral_recordMeasureAt M n _ t.2.1, recordAt_eq, recordMean, liveMean, live]
    exact (((continuous_finsetSum _ fun i _ => f.continuous.comp (hinit i)).div_const _).add
      ((continuous_finsetSum _ fun i _ => f.continuous.comp (hbirth (i+1))).div_const _)).add
      ((continuous_const.mul (f.continuous.comp (hbirth _))).div_const _)

/-- The laws of the interpolated historical finite measures are tight on the space
of continuous weak-measure paths over the fixed horizon. -/
theorem isTightMeasureSet_recordMeasurePath (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    IsTightMeasureSet (range (fun n =>
      (runLaw M.toSamplerData n).map (fun ω => recordMeasurePath M n ω H))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨P, hP, hfail⟩ := recordMeasurePath_compact_containment M hH hε
  refine ⟨P, hP, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Measure.map_apply (measurable_recordMeasurePath M n H) hP.measurableSet.compl]
  exact (hfail n).le

end NestedSampling
