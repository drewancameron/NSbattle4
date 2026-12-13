module

public import EvidencePoissonTimes
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi

/-! # C1 (44–45) from a common stream of exponential waiting times -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal
namespace NestedSampling
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {s t : ℝ}

local instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

def poissonWaitLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => expMeasure 1

instance : IsProbabilityMeasure poissonWaitLaw := by unfold poissonWaitLaw; infer_instance

/-- Time of arrival number n + 1, with the first wait indexed by zero. -/
def poissonArrival (s : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => s + w 0
  | n+1 => poissonArrival (s + w 0) (fun j => w (j+1)) n

theorem poissonArrival_eq_sum (s : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    poissonArrival s w n = s + ∑ i ∈ Finset.range (n+1), w i := by
  induction n generalizing s w with
  | zero => simp [poissonArrival]
  | succ n ih =>
    rw [poissonArrival, ih, Finset.sum_range_succ' w]
    ring

theorem measurable_poissonArrival {s : Ω → ℝ} {w : Ω → ℕ → ℝ}
    (hs : Measurable s) (hw : Measurable w) (n : ℕ) :
    Measurable (fun y => poissonArrival (s y) (w y) n) := by
  induction n generalizing s w with
  | zero => exact hs.add hw.eval
  | succ n ih =>
    exact ih (w := fun y j => w y (j+1)) (hs.add (hw.eval (a := 0)))
      (Measurable.of_eval fun j => hw.eval (a := j+1))

def poissonTimesAt (s : ℝ) (w : ℕ → ℝ) (n : ℕ) : PoissonTimes :=
  ⟨n, fun i => poissonArrival s w i.val⟩

/-- Keep arrivals before the first strict crossing. A stream with no
crossing returns the empty list. -/
def poissonFromWaits (s t : ℝ) (w : ℕ → ℝ) : PoissonTimes :=
  if h : ∃ n, t < poissonArrival s w n then poissonTimesAt s w (Nat.find h) else poissonTimesAt s w 0

theorem measurable_poissonFromWaits {s t : Ω → ℝ} {w : Ω → ℕ → ℝ}
    (hs : Measurable s) (ht : Measurable t) (hw : Measurable w) :
    Measurable (fun y => poissonFromWaits (s y) (t y) (w y)) := by
  let E := {y | ∃ n, t y < poissonArrival (s y) (w y) n}
  have hp (n : ℕ) := measurableSet_lt ht (measurable_poissonArrival hs hw n)
  have he : MeasurableSet E := by
    simp only [E, ofPred_exists]
    exact MeasurableSet.iUnion hp
  have hm (n : ℕ) : Measurable (fun y => poissonTimesAt (s y) (w y) n) :=
    (measurable_poissonTimes_mk n).comp
      (Measurable.of_eval fun i => measurable_poissonArrival hs hw i.val)
  have hfind : Measurable (fun y : E => poissonTimesAt (s y) (w y) (Nat.find y.2)) :=
    Measurable.find (f := fun i (y : E) => poissonTimesAt (s y) (w y) i)
      (p := fun i (y : E) => t y < poissonArrival (s y) (w y) i)
      (fun i => (hm i).comp measurable_subtype_coe)
      (fun i => measurable_subtype_coe (hp i)) (fun y => y.2)
  exact Measurable.dite hfind ((hm 0).comp measurable_subtype_coe) he

private theorem split_wait :
    MeasurePreserving (fun w : ℕ → ℝ => (w 0, fun j => w (j+1)))
      poissonWaitLaw ((expMeasure 1).prod poissonWaitLaw) := by
  have hi : iIndepFun (fun i (w : ℕ → ℝ) => w i) poissonWaitLaw :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hs := hi.indepFun_set {0} (Ioi 0) (by simp) (fun i => measurable_pi_apply i)
  have hd : IndepFun (fun w => w 0) (fun w j => w (j+1)) poissonWaitLaw :=
    hs.comp (φ := fun x : ({0} : Set ℕ) → ℝ => x ⟨0, by simp⟩)
      (ψ := fun (x : Ioi (0 : ℕ) → ℝ) (j : ℕ) => x ⟨j+1, by simp⟩)
      (by fun_prop) (by fun_prop)
  refine ⟨by fun_prop, ?_⟩
  rw [hd.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (Measurable.of_eval fun j => measurable_pi_apply (j+1)).aemeasurable]
  unfold poissonWaitLaw
  rw [Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj
    (f := Nat.succ) Nat.succ_injective]

private theorem cons_simplex (v : ℝ) (u : Fin k → ℝ) :
    Fin.cons v u ∈ timeSimplex (k+1) s t ↔ v ∈ Ioo s t ∧ u ∈ timeSimplex k v t := by
  constructor
  · rintro ⟨hm,hb⟩
    exact ⟨hb 0, fun i j h => hm (Fin.succ_lt_succ_iff.mpr h),
      fun i => ⟨hm (Fin.succ_pos i), (hb i.succ).2⟩⟩
  · rintro ⟨hv,hm,hb⟩
    constructor
    · intro i j h
      cases j using Fin.cases with
      | zero => exact False.elim (Fin.not_lt_zero _ h)
      | succ j =>
        cases i using Fin.cases with
        | zero => exact (hb j).1
        | succ i => exact hm (Fin.succ_lt_succ_iff.mp h)
    · intro i
      cases i using Fin.cases with
      | zero => exact hv
      | succ i => exact ⟨hv.1.trans (hb i).1, (hb i).2⟩

private def good (s t : ℝ) (k : ℕ) (A : Set (Fin k → ℝ)) : Set (ℕ → ℝ) :=
  {w | t < poissonArrival s w k ∧ (fun i : Fin k => poissonArrival s w i.val) ∈ A ∩ timeSimplex k s t}

private theorem measurable_good {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    MeasurableSet (good s t k A) :=
  (measurableSet_lt measurable_const (measurable_poissonArrival measurable_const measurable_id k)).inter
    ((hA.inter (measurableSet_timeSimplex k s t)).preimage
      (Measurable.of_eval fun i => measurable_poissonArrival measurable_const measurable_id i.val))

private def joinWait (p : ℝ × (ℕ → ℝ)) (i : ℕ) : ℝ := Nat.casesOn i p.1 p.2

private theorem join_wait_preserving :
    MeasurePreserving joinWait ((expMeasure 1).prod poissonWaitLaw) poissonWaitLaw := by
  have hj : Measurable joinWait := by
    apply Measurable.of_eval
    rintro (_|i)
    · exact measurable_fst
    · exact measurable_snd.eval
  refine ⟨hj, ?_⟩
  rw [← split_wait.map_eq, Measure.map_map hj split_wait.measurable]
  have h : joinWait ∘ (fun w : ℕ → ℝ => (w 0, fun j => w (j+1))) = id := by
    funext w i
    cases i <;> rfl
  rw [h, Measure.map_id]

private def joinTime (p : ℝ × (Fin k → ℝ)) : Fin (k+1) → ℝ := Fin.cons p.1 p.2

private theorem join_time_preserving :
    MeasurePreserving (joinTime (k := k)) (volume.prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
  convert h using 1
  funext p
  simp [joinTime, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private theorem first_section (x : ℝ) (A : Set (Fin (k+1) → ℝ)) :
    Prod.mk x ⁻¹' (joinWait ⁻¹' good s t (k+1) A) =
      if s+x ∈ Ioo s t then good (s+x) t k (Fin.cons (α := fun _ : Fin (k+1) => ℝ) (s+x) ⁻¹' A) else ∅ := by
  ext w
  have h : (fun i : Fin (k+1) => poissonArrival s (joinWait (x,w)) i.val) =
      Fin.cons (s+x) (fun i : Fin k => poissonArrival (s+x) w i.val) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp [poissonArrival, joinWait]
  have hn : poissonArrival s (joinWait (x,w)) (k+1) = poissonArrival (s+x) w k := rfl
  by_cases hx : s+x ∈ Ioo s t <;> simp [good, h, hn, cons_simplex, hx]

private theorem volume_section (v : ℝ) (A : Set (Fin (k+1) → ℝ)) :
    Prod.mk v ⁻¹' (joinTime ⁻¹' (A ∩ timeSimplex (k+1) s t)) =
      if v ∈ Ioo s t then Fin.cons (α := fun _ : Fin (k+1) => ℝ) v ⁻¹' A ∩ timeSimplex k v t else ∅ := by
  ext w
  by_cases hv : v ∈ Ioo s t <;> simp [joinTime, cons_simplex, hv]

private theorem exp_survival (h : 0 ≤ s) : expMeasure 1 (Ioi s) = ENNReal.ofReal (Real.exp (-s)) := by
  rw [← ofReal_measureReal, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, ite_eq_left h, one_mul, sub_sub_cancel]

private theorem good_zero (hst : s ≤ t) {A : Set (Fin 0 → ℝ)} :
    poissonWaitLaw (good s t 0 A) =
      ENNReal.ofReal (Real.exp (-(t-s))) * volume (A ∩ timeSimplex 0 s t) := by
  let z : Fin 0 → ℝ := Fin.elim0
  have he : timeSimplex 0 s t = univ := by ext; simp [timeSimplex, StrictMono]
  by_cases hA : z ∈ A
  · have hu : A = univ := eq_univ_of_forall fun x => (Subsingleton.elim z x) ▸ hA
    have he' : good s t 0 A = (fun w : ℕ → ℝ => w 0) ⁻¹' Ioi (t-s) := by
      ext w
      simp [good, he, hu, poissonArrival, sub_lt_iff_lt_add']
    erw [he', (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) 0).measure_preimage
      measurableSet_Ioi.nullMeasurableSet, exp_survival (sub_nonneg.mpr hst)]
    simp [hu,he,volume_pi]
  · have hu : A = ∅ := eq_empty_of_forall_notMem fun x => (Subsingleton.elim z x) ▸ hA
    simp [good,hu]

private theorem measure_good (hst : s ≤ t) {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    poissonWaitLaw (good s t k A) =
      ENNReal.ofReal (Real.exp (-(t-s))) * volume (A ∩ timeSimplex k s t) := by
  induction k generalizing s with
  | zero => exact good_zero hst
  | succ k ih =>
    have hm := measurable_good (s := s) (t := t) hA
    have hn := hA.inter (measurableSet_timeSimplex (k+1) s t)
    have hd : Measurable (exponentialPDF 1) :=
      (measurable_exponentialPDFReal 1).ennreal_ofReal
    have he : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
    rw [← join_wait_preserving.measure_preimage hm.nullMeasurableSet,
      Measure.prod_apply (hm.preimage join_wait_preserving.measurable),
      ← join_time_preserving.measure_preimage hn.nullMeasurableSet,
      Measure.prod_apply (hn.preimage join_time_preserving.measurable), he,
      lintegral_withDensity_eq_lintegral_mul _ hd
        (measurable_measure_prodMk_left (hm.preimage join_wait_preserving.measurable)),
      ← lintegral_add_left_eq_self (μ := volume) (fun v => volume
        (Prod.mk v ⁻¹' (joinTime ⁻¹' (A ∩ timeSimplex (k+1) s t)))) s,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [Pi.mul_apply, first_section, volume_section]
    by_cases hx : s + x ∈ Ioo s t
    · have hx' : 0 ≤ x := by linarith [hx.1]
      have ha : MeasurableSet (Fin.cons (α := fun _ : Fin (k+1) => ℝ) (s+x) ⁻¹' A) :=
        hA.preimage (join_time_preserving.measurable.comp (measurable_const.prodMk measurable_id))
      rw [ite_eq_left hx, ite_eq_left hx, ih hx.2.le ha, exponentialPDF_of_nonneg hx',
        one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      ring_nf
    · simp [hx]

private def visits (s t : ℝ) (B : Set PoissonTimes) (n : ℕ) :=
  good s t n ((fun u => (⟨n,u⟩ : PoissonTimes)) ⁻¹' B)

private theorem visits_measure (hst : s ≤ t) {B : Set PoissonTimes} (hB : MeasurableSet B) :
    poissonWaitLaw (⋃ n, visits s t B n) = poissonTimesLaw s t B := by
  have hd : Pairwise (Function.onFun Disjoint (visits s t B)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    rcases hij.lt_or_gt with h|h
    · exact hi.1.not_ge (hj.2.2.2 ⟨i,h⟩).2.le
    · exact hj.1.not_ge (hi.2.2.2 ⟨j,h⟩).2.le
  rw [measure_iUnion hd (fun i => measurable_good (hB.preimage (measurable_poissonTimes_mk i))),
    poissonTimesLaw, orderedTimesMeasure, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hB,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  rw [visits, measure_good hst (hB.preimage (measurable_poissonTimes_mk i)),
    Measure.map_apply (measurable_poissonTimes_mk i) hB,
    Measure.restrict_apply (hB.preimage (measurable_poissonTimes_mk i))]

/-- On any fixed finite interval, the stream crosses the endpoint after
finitely many waits. All preceding arrivals are strictly inside the interval. -/
theorem poissonFromWaits_terminates (hst : s ≤ t) :
    ∀ᵐ w ∂poissonWaitLaw, ∃ n, t < poissonArrival s w n ∧
      (fun i : Fin n => poissonArrival s w i.val) ∈ timeSimplex n s t := by
  have : IsProbabilityMeasure (poissonTimesLaw s t) := isProbabilityMeasure_poissonTimesLaw hst
  have hm : MeasurableSet (⋃ n, visits s t univ n) :=
    MeasurableSet.iUnion fun n => measurable_good (MeasurableSet.univ.preimage
      (measurable_poissonTimes_mk n))
  have he : ∀ᵐ w ∂poissonWaitLaw, w ∈ ⋃ n, visits s t univ n := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hm).mpr ((visits_measure hst .univ).trans measure_univ)
  filter_upwards [he] with w hw
  obtain ⟨n,hn⟩ := mem_iUnion.mp hw
  exact ⟨n,hn.1,hn.2.2⟩

/-- The common waiting stream realizes the Janossy law in C1 (44–45). -/
theorem poissonFromWaits_preserving (hst : s ≤ t) :
    MeasurePreserving (poissonFromWaits s t) poissonWaitLaw (poissonTimesLaw s t) := by
  have hm : Measurable (poissonFromWaits s t) :=
    measurable_poissonFromWaits measurable_const measurable_const measurable_id
  have : IsProbabilityMeasure (poissonTimesLaw s t) := isProbabilityMeasure_poissonTimesLaw hst
  refine ⟨hm, Eq.symm (Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.mpr ?_) ?_)⟩
  · intro B hB
    rw [Measure.map_apply hm hB, ← visits_measure hst hB]
    apply measure_mono
    intro w hw
    obtain ⟨n,hn⟩ := mem_iUnion.mp hw
    have h : ∃ i, t < poissonArrival s w i := ⟨n,hn.1⟩
    have he : Nat.find h = n := (Nat.find_eq_iff h).mpr ⟨hn.1,
      fun i hi => (hn.2.2.2 ⟨i,hi⟩).2.le.not_gt⟩
    rw [mem_preimage, poissonFromWaits, dite_eq_left h, he]
    exact hn.2.1
  · rw [Measure.map_apply hm .univ, preimage_univ, measure_univ, measure_univ]

/-- The waiting-time transform specified before C1 (44). -/
theorem neg_log_unitDraw_preserving :
    MeasurePreserving (fun u => -Real.log u) unitDraw (expMeasure 1) := by
  have hm : Measurable (fun u => -Real.log u) := Real.measurable_log.neg
  refine ⟨hm, Measure.ext_of_Iic _ _ fun x => ?_⟩
  have he : (fun u => -Real.log u) ⁻¹' Iic x ∩ Ioo 0 1 = Ico (Real.exp (-x)) 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ico]
    constructor
    · rintro ⟨h,hu,ht⟩
      exact ⟨(Real.le_log_iff_exp_le hu).mp (by linarith),ht⟩
    · rintro ⟨h,ht⟩
      have hu := (Real.exp_pos _).trans_le h
      exact ⟨by linarith [(Real.le_log_iff_exp_le hu).mpr h], hu, ht⟩
  rw [Measure.map_apply hm measurableSet_Iic, unitDraw,
    Measure.restrict_apply (hm measurableSet_Iic), he, Real.volume_Ico,
    ← ofReal_cdf, cdf_expMeasure_eq zero_lt_one, one_mul]
  split
  · rfl
  · next hx =>
    rw [ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero]
    exact sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by linarith))

theorem poissonWaitLaw_from_uniform :
    MeasurePreserving (fun u : ℕ → ℝ => fun i => -Real.log (u i))
      (Measure.infinitePi fun _ : ℕ => unitDraw) poissonWaitLaw := by
  refine ⟨Measurable.of_eval fun i => Real.measurable_log.neg.comp (measurable_pi_apply i), ?_⟩
  rw [Measure.infinitePi_map_pi (f := fun _ u => -Real.log u) _ (fun _ => Real.measurable_log.neg)]
  simp only [neg_log_unitDraw_preserving.map_eq, poissonWaitLaw]

/-- One common iid uniform stream realizes all fixed-endpoint Poisson laws. -/
theorem poissonFromUniforms_preserving (hst : s ≤ t) :
    MeasurePreserving (fun u : ℕ → ℝ => poissonFromWaits s t (fun i => -Real.log (u i)))
      (Measure.infinitePi fun _ : ℕ => unitDraw) (poissonTimesLaw s t) :=
  (poissonFromWaits_preserving hst).comp poissonWaitLaw_from_uniform

end NestedSampling
