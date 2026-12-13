module

public import MassRegularity
public import PriorMass
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

/-! # C1 (26)–(28), (33). Fitted strict potential cuts -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace NestedSampling
variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

namespace EvidenceCalibration

def cdf (z : Fin m → ℝ) (u : ℝ) : ℝ :=
  ((Finset.univ.filter (fun i => z i ≤ u)).card : ℝ) / m

theorem measurable_cdf {z : Ω → Fin m → ℝ} {u : Ω → ℝ}
    (hz : Measurable z) (hu : Measurable u) :
    Measurable (fun ω => cdf (z ω) (u ω)) := by
  simp only [cdf, ← Finset.sum_boole]
  exact (Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (measurableSet_le ((measurable_pi_apply i).comp hz) hu)
      measurable_const measurable_const).div measurable_const

/-- Zero-based index of the order statistic of rank ⌈ma⌉. -/
def rank (a : ℝ) (h : a ∈ Ioo 0 1 ∧ 0 < m) : Fin m :=
  ⟨⌈a * m⌉₊ - 1, by
    have hm : (0 : ℝ) < m := by exact_mod_cast h.2
    have hle : ⌈a * m⌉₊ ≤ m := Nat.ceil_le.mpr (by nlinarith [h.1.2])
    have := Nat.ceil_pos.mpr (mul_pos h.1.1 hm)
    omega⟩

theorem cdf_lt_iff (z : Fin m → ℝ) (e : Equiv.Perm (Fin m)) (hs : Monotone (z ∘ e))
    {a : ℝ} (h : a ∈ Ioo 0 1 ∧ 0 < m) (u : ℝ) :
    cdf z u < a ↔ u < z (e (rank a h)) := by
  let k := rank a h
  have hm : (0 : ℝ) < m := by exact_mod_cast h.2
  have hk : k.val + 1 = ⌈a * m⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr (mul_pos h.1.1 hm))
  have he : (Finset.univ.filter (fun i => z i ≤ u)).card =
      (Finset.univ.filter (fun i => z (e i) ≤ u)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [cdf, div_lt_iff₀ hm, he, ← not_le, ← Nat.ceil_le, ← hk, not_le, Nat.lt_succ_iff]
  constructor
  · intro hc
    by_contra! hn
    have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun i => z (e i) ≤ u) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs (Finset.mem_Iic.mp hi)).trans hn⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hu
    have hsub : Finset.univ.filter (fun i => z (e i) ≤ u) ⊆ Finset.Iio k := by
      intro i hi
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun hki =>
        hu.not_ge ((hs hki).trans (Finset.mem_filter.mp hi).2))
    simpa only [Fin.card_Iio] using Finset.card_le_card hsub

/-- The finite branch of C1 (26). The full endpoint is handled by a separate
disjunct in the cut. The empty sample defaults to zero in the interior. -/
def quantile (z : Fin m → ℝ) (a : ℝ) : ℝ :=
  if h : a ∈ Ioo 0 1 ∧ 0 < m then z (Tuple.sort z (rank a h)) else 0

theorem measurable_quantile {z : Ω → Fin m → ℝ} {a : Ω → ℝ}
    (hz : Measurable z) (ha : Measurable a) :
    Measurable (fun ω => quantile (z ω) (a ω)) := by
  apply measurable_of_Ioi
  intro u
  have he : (fun ω => quantile (z ω) (a ω)) ⁻¹' Ioi u =
      {ω | (a ω ∈ Ioo 0 1 ∧ 0 < m) ∧ cdf (z ω) u < a ω} ∪
      {ω | ¬(a ω ∈ Ioo 0 1 ∧ 0 < m) ∧ u < 0} := by
    ext ω
    by_cases h : a ω ∈ Ioo 0 1 ∧ 0 < m
    · simp only [mem_preimage, mem_Ioi, quantile, mem_union, mem_ofPred_eq,
        h, true_and, not_true, false_and, or_false]
      exact (cdf_lt_iff _ _ (Tuple.monotone_sort _) h u).symm
    · simp only [mem_preimage, mem_Ioi, quantile, dite_false, mem_union, mem_ofPred_eq,
        h, false_and, not_false_eq_true, true_and, false_or]
  rw [he]
  have hb : MeasurableSet {ω | a ω ∈ Ioo 0 1 ∧ 0 < m} :=
    (measurableSet_Ioo.preimage ha).inter (MeasurableSet.const _)
  exact (hb.inter (measurableSet_lt (measurable_cdf hz measurable_const) ha)).union
    (hb.compl.inter (MeasurableSet.const _))

end EvidenceCalibration

open EvidenceCalibration

def fittedCut (M : Model d) (X : Fin m → Point d) (a : ℝ) (x : Point d) : Prop :=
  1 ≤ a ∨ M.V x < quantile (M.V ∘ X) a

def fittedMass (M : Model d) (X : Fin m → Point d) (a : ℝ) : ℝ :=
  if 1 ≤ a then 1 else M.sublevelCDF (quantile (M.V ∘ X) a)

theorem fittedCut_iff (M : Model d) (X : Fin m → Point d) (a : ℝ) (x : Point d) :
    fittedCut M X a x ↔ M.mass x < fittedMass M X a := by
  by_cases ha : 1 ≤ a
  · simp [fittedCut, fittedMass, ha, M.mass_lt_one]
  have hq : 0 ≤ quantile (M.V ∘ X) a := by
    unfold quantile
    split
    · exact M.V_nonneg _
    · exact le_rfl
  simp only [fittedCut, fittedMass, ha, false_or, ite_false]
  exact (M.strictMonoOn_sublevelCDF.lt_iff_lt (M.V_nonneg x) hq).symm

theorem measurable_fittedMass (M : Model d) {X : Ω → Fin m → Point d} {a : Ω → ℝ}
    (hX : Measurable X) (ha : Measurable a) :
    Measurable (fun ω => fittedMass M (X ω) (a ω)) :=
  Measurable.ite (measurableSet_le measurable_const ha) measurable_const
    (M.measurable_sublevelCDF.comp (measurable_quantile (z := fun ω => M.V ∘ X ω)
      (Measurable.of_eval fun i =>
        M.V_smooth.continuous.measurable.comp ((measurable_pi_apply i).comp hX)) ha))

theorem measurableSet_fittedCut (M : Model d) {X : Ω → Fin m → Point d} {a : Ω → ℝ}
    {x : Ω → Point d} (hX : Measurable X) (ha : Measurable a) (hx : Measurable x) :
    MeasurableSet {ω | fittedCut M (X ω) (a ω) (x ω)} := by
  simp only [fittedCut_iff]
  exact measurableSet_lt (M.measurable_mass.comp hx) (measurable_fittedMass M hX ha)

theorem fittedMass_mem_Icc (M : Model d) (X : Fin m → Point d) (a : ℝ) :
    fittedMass M X a ∈ Icc 0 1 := by
  unfold fittedMass
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨measureReal_nonneg, measureReal_le_one⟩

@[simp] theorem fittedMass_zero (M : Model d) (X : Fin m → Point d) :
    fittedMass M X 0 = 0 := by
  obtain ⟨x, hx⟩ := M.minimum_zero
  have he : M.sublevelCDF (M.V x) = 0 := (M.mass_eq_zero_iff x).mpr hx
  rw [hx] at he
  simp [fittedMass, quantile, he]

@[simp] theorem fittedMass_one (M : Model d) (X : Fin m → Point d) :
    fittedMass M X 1 = 1 := by simp [fittedMass]

@[simp] theorem not_fittedCut_zero (M : Model d) (X : Fin m → Point d) (x : Point d) :
    ¬ fittedCut M X 0 x := by
  simp [fittedCut_iff, Model.mass, ENNReal.toReal_nonneg]

@[simp] theorem fittedCut_one (M : Model d) (X : Fin m → Point d) (x : Point d) :
    fittedCut M X 1 x := by simp [fittedCut]

theorem prior_fittedCut (M : Model d) (X : Fin m → Point d) (a : ℝ) :
    M.prior.real {x | fittedCut M X a x} = fittedMass M X a := by
  have ha := fittedMass_mem_Icc M X a
  simp only [fittedCut_iff]
  change M.prior.real (M.mass ⁻¹' Iio (fittedMass M X a)) = _
  rw [← map_measureReal_apply M.measurable_mass measurableSet_Iio, M.map_mass,
    measureReal_def, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioo, min_eq_left ha.2,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha.1]

theorem cdf_lt_iff_lt_fittedMass (M : Model d) (X : Fin m → Point d)
    (hm : 0 < m) {a : ℝ} (ha : a ∈ Ioo 0 1) (u : ℝ) :
    cdf (M.mass ∘ X) u < a ↔ u < fittedMass M X a := by
  have hs : Monotone ((M.mass ∘ X) ∘ Tuple.sort (M.V ∘ X)) :=
    M.monotone_sublevelCDF.comp (Tuple.monotone_sort (M.V ∘ X))
  rw [cdf_lt_iff _ _ hs ⟨ha,hm⟩, fittedMass, ite_eq_right ha.2.not_ge, quantile,
    dite_eq_left (show a ∈ Ioo 0 1 ∧ 0 < m from ⟨ha,hm⟩)]
  rfl

theorem monotoneOn_fittedMass (M : Model d) (X : Fin m → Point d) (hm : 0 < m) :
    MonotoneOn (fittedMass M X) (Icc 0 1) := by
  intro a ha b hb hab
  rcases ha.1.eq_or_lt with he | ha'
  · rw [← he, fittedMass_zero]
    exact (fittedMass_mem_Icc M X b).1
  rcases hb.2.eq_or_lt with he | hb'
  · rw [he, fittedMass_one]
    exact (fittedMass_mem_Icc M X a).2
  apply le_of_forall_lt_imp_le_of_dense
  intro u hu
  exact ((cdf_lt_iff_lt_fittedMass M X hm ⟨ha'.trans_le hab,hb'⟩ u).mp
    (((cdf_lt_iff_lt_fittedMass M X hm ⟨ha',hab.trans_lt hb'⟩ u).mpr hu).trans_le hab)).le

/-- C1 (33), sharpened by using the left limit at the order statistic.
No distinctness hypothesis on the calibration points is needed. -/
theorem abs_fittedMass_sub_le (M : Model d) (X : Fin m → Point d) (hm : 0 < m)
    {ε : ℝ} (hG : ∀ u ∈ Icc (0:ℝ) 1, |cdf (M.mass ∘ X) u - u| ≤ ε)
    {a : ℝ} (ha : a ∈ Icc 0 1) : |fittedMass M X a - a| ≤ ε := by
  have hε := (abs_nonneg _).trans (hG a ha)
  rcases ha.1.eq_or_lt with he | hl
  · simpa [← he] using hε
  rcases ha.2.eq_or_lt with he | hr
  · simpa [he] using hε
  have hg := cdf_lt_iff_lt_fittedMass M X hm ⟨hl,hr⟩
  have hα := fittedMass_mem_Icc M X a
  apply abs_le.mpr
  constructor
  · have := le_of_not_gt (mt (hg _).mp (lt_irrefl (fittedMass M X a)))
    linarith [(abs_le.mp (hG _ hα)).2]
  · apply sub_le_iff_le_add.mpr
    apply le_of_forall_lt_imp_le_of_dense
    intro u hu
    by_cases hu0 : 0 ≤ u
    · linarith [(abs_le.mp (hG u ⟨hu0,hu.le.trans hα.2⟩)).1, (hg u).mpr hu]
    · linarith

/-- A single event for all positive target masses, including random targets
chosen after calibration. -/
theorem ae_fittedMass_pos (M : Model d) (hm : 0 < m) :
    ∀ᵐ X ∂Measure.pi (fun _ : Fin m => M.prior), ∀ a : ℝ, 0 < a → 0 < fittedMass M X a := by
  have hp : ∀ᵐ x ∂M.prior, 0 < M.mass x := by
    apply ae_of_ae_map (p := fun u : ℝ => 0 < u) M.measurable_mass.aemeasurable
    rw [M.map_mass]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hu => hu.1
  have hall : ∀ᵐ X ∂Measure.pi (fun _ : Fin m => M.prior), ∀ i, 0 < M.mass (X i) :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin m => M.prior) i).quasiMeasurePreserving.ae hp
  filter_upwards [hall] with X hX a ha
  by_cases h : 1 ≤ a
  · simp [fittedMass, h]
  · rw [fittedMass, ite_eq_right h, quantile,
      dite_eq_left (show a ∈ Ioo 0 1 ∧ 0 < m from ⟨⟨ha,lt_of_not_ge h⟩,hm⟩)]
    exact hX _

/-- C1 (28), after integrating the uniform accept/reject draw. -/
def fittedAttemptTest (M : Model d) (X : Fin m → Point d) (a : ℝ)
    (f : Point d → ℝ) (x : Point d) : ℝ := by
  classical
  exact ∫ e, let y := x + e
             let α := if fittedCut M X a y then min 1 (M.p y / M.p x) else 0
             α * f y + (1 - α) * f x ∂M.proposal

theorem fittedAttemptTest_eq (M : Model d) (X : Fin m → Point d) (a : ℝ) :
    fittedAttemptTest M X a = attemptTest M (fittedMass M X a) := by
  funext f x
  simp [fittedAttemptTest, attemptTest, fittedCut_iff, M.p_pos]

def fittedReplacementTest (M : Model d) (X : Fin m → Point d) (a : ℝ) :
    (Point d → ℝ) → Point d → ℝ :=
  (fittedAttemptTest M X a)^[M.T]

theorem fittedReplacementTest_eq (M : Model d) (X : Fin m → Point d) (a : ℝ) :
    fittedReplacementTest M X a = replacementTest M (fittedMass M X a) := by
  rw [fittedReplacementTest, fittedAttemptTest_eq]
  rfl

end NestedSampling
