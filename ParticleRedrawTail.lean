module

public import ParticleRedrawTransition
public import RefreshCutoffMoments

/-! # A geometric two-step bound for strict clearance by two particles

The one-step failure probability is bounded by 1-a when just one rank
has cleared. Thus two fresh draws below a suffice even if the initial
ranks coincide or one is exactly at the threshold. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling NestedSampling.RefreshSchedule Set Filter
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d) {a : ℝ}

private def bad (a x y : ℝ) := if max x y < a then (0:ℝ) else 1
private def oneMore (a x y : ℝ) :=
  if max x y < a then (0:ℝ) else if min x y < a then 1-a else 1

private theorem below_cost (ha : a ∈ Ioo (0:ℝ) 1) {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ f u)
    (b c : ℝ) (h : ∀ u, f u ≤ if u < a then b else c) :
    (∫ u in Ioo (0:ℝ) 1, f u) ≤ a*b + (1-a)*c := by
  let A := Ioo (0:ℝ) 1
  let ν := volume.restrict A
  have hm : MeasurableSet (Iio a) := measurableSet_Iio
  have hA : ν.real (Iio a) = a := by
    rw [Measure.real,Measure.restrict_apply hm]
    unfold A
    rw [Iio_inter_Ioo,min_eq_left ha.2.le,← Measure.real,Real.volume_real_Ioo_of_le ha.1.le,sub_zero]
  have hc : ν.real (Iio a)ᶜ = 1-a := by
    rw [measureReal_compl hm,hA]
    simp [ν,A,Measure.real,Real.volume_Ioo]
  have hi : Integrable ((Iio a).piecewise (fun _ => b) (fun _ => c)) ν :=
    Integrable.piecewise hm.nullMeasurableSet (integrable_const _) (integrable_const _)
  refine (integral_mono_of_nonneg (ae_of_all _ hf) hi (ae_of_all _ h)).trans_eq ?_
  rw [integral_piecewise hm integrableOn_const integrableOn_const,setIntegral_const,
    setIntegral_const,hA,hc,smul_eq_mul,smul_eq_mul]

private theorem oneMore_mem (ha : a ∈ Ioo (0:ℝ) 1) (x y : ℝ) : oneMore a x y ∈ Icc (0:ℝ) 1 := by
  unfold oneMore
  split_ifs <;> constructor <;> linarith [ha.1,ha.2]

private theorem step_bad (ha : a ∈ Ioo (0:ℝ) 1) {x y : ℝ} (hxy : x ≤ y) :
    redrawStep (bad a) x y ≤ oneMore a x y := by
  unfold redrawStep oneMore
  rw [max_eq_right hxy,min_eq_left hxy]
  by_cases hy : y < a
  · rw [ite_eq_left hy]
    refine (below_cost ha (fun _ => by unfold bad; split_ifs <;> norm_num) 0 0 ?_).trans (by simp)
    intro u
    unfold bad
    split_ifs <;> grind
  rw [ite_eq_right hy]
  by_cases hx : x < a
  · rw [ite_eq_left hx]
    refine (below_cost ha (fun _ => by unfold bad; split_ifs <;> norm_num) 0 1 ?_).trans (by simp)
    intro u
    unfold bad
    split_ifs <;> grind
  rw [ite_eq_right hx]
  refine (below_cost ha (fun _ => by unfold bad; split_ifs <;> norm_num) 1 1 ?_).trans (by simp)
  intro u
  unfold bad
  split_ifs <;> norm_num

private theorem step_oneMore (ha : a ∈ Ioo (0:ℝ) 1) {x y : ℝ} (hxy : x ≤ y) :
    redrawStep (oneMore a) x y ≤ (1-a^2) * bad a x y := by
  unfold redrawStep bad
  rw [max_eq_right hxy]
  by_cases hy : y < a
  · rw [ite_eq_left hy,mul_zero]
    refine (below_cost ha (fun _ => (oneMore_mem ha _ _).1) 0 0 ?_).trans (by simp)
    intro u
    unfold oneMore
    split_ifs <;> grind
  rw [ite_eq_right hy,mul_one]
  refine (below_cost ha (fun _ => (oneMore_mem ha _ _).1) (1-a) 1 ?_).trans_eq (by ring)
  intro u
  unfold oneMore
  split_ifs <;> grind

theorem redrawTest_integrable (W : ℝ → ℝ → ℝ)
    (hm : Measurable (fun z : ℝ × ℝ => W z.1 z.2)) (hb : ∃ B, ∀ x y, |W x y| ≤ B) (k : ℕ) :
    Integrable (fun ω => redrawTest M W ((priorRedraw M).live 0 ω k)) (runLaw M.toSamplerData 0) := by
  obtain ⟨B,hB⟩ := hb
  have h (i : Label 0) : Measurable (fun ω => M.mass ((priorRedraw M).live 0 ω k i)) :=
    M.measurable_mass.comp ((measurable_pi_apply i).comp ((priorRedraw M).measurable_live 0 k))
  exact .of_bound (hm.comp ((h 0).prodMk (h 1))).aestronglyMeasurable B
    (ae_of_all _ fun _ => hB _ _)

private theorem bad_prob (a : ℝ) (k : ℕ) :
    (∫ ω, redrawTest M (bad a) ((priorRedraw M).live 0 ω k) ∂runLaw M.toSamplerData 0) =
      (runLaw M.toSamplerData 0).real {ω | a ≤ (priorRedraw M).currentMass 0 ω k} := by
  let A := {ω | a ≤ (priorRedraw M).currentMass 0 ω k}
  have ha : MeasurableSet A := measurableSet_le measurable_const ((priorRedraw M).measurable_currentMass 0 k)
  rw [← setIntegral_one_eq_measureReal,← integral_indicator ha]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change (if redrawHigh M _ < a then (0:ℝ) else 1) = _
  rw [redrawHigh_eq]
  by_cases h : (priorRedraw M).currentMass 0 ω k < a
  · simp [A,h,not_le.mpr h]
  · simp [A,h,le_of_not_gt h]

theorem redraw_two_step (hT : M.T = 1) (ha : a ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    let μ := runLaw M.toSamplerData 0
    let S := priorRedraw M
    μ.real {ω | a ≤ S.currentMass 0 ω (k+2)} ≤ (1-a^2) * μ.real {ω | a ≤ S.currentMass 0 ω k} := by
  intro μ S
  have hm : Measurable (fun p : ℝ × ℝ => bad a p.1 p.2) :=
    Measurable.ite (measurableSet_lt (measurable_fst.max measurable_snd) measurable_const)
      measurable_const measurable_const
  have hb : ∃ C, ∀ x y, |bad a x y| ≤ C :=
    ⟨1,fun _ _ => by unfold bad; split <;> norm_num⟩
  have hs : ∀ x y, bad a x y = bad a y x := by intros; unfold bad; rw [max_comm]
  have hm' : Measurable (fun p : ℝ × ℝ => oneMore a p.1 p.2) :=
    Measurable.ite (measurableSet_lt (measurable_fst.max measurable_snd) measurable_const)
      measurable_const (Measurable.ite (measurableSet_lt (measurable_fst.min measurable_snd)
        measurable_const) measurable_const measurable_const)
  have hb' : ∃ C, ∀ x y, |oneMore a x y| ≤ C := by
    refine ⟨1,fun x y => ?_⟩
    rw [abs_of_nonneg (oneMore_mem ha x y).1]
    exact (oneMore_mem ha x y).2
  have hs' : ∀ x y, oneMore a x y = oneMore a y x := by intros; unfold oneMore; rw [max_comm,min_comm]
  rw [← bad_prob M a (k+2),← bad_prob M a k,redraw_transition M hT _ hm hb hs (k+1)]
  refine le_trans ?_ (b := ∫ ω, redrawTest M (oneMore a) (S.live 0 ω (k+1)) ∂μ) ?_
  · refine integral_mono_of_nonneg ?_ (redrawTest_integrable M _ hm' hb' (k+1)) ?_
    · refine ae_of_all _ fun ω => ?_
      dsimp only [Pi.zero_apply,redrawStep]
      exact integral_nonneg fun _ => by unfold bad; split_ifs <;> norm_num
    · refine ae_of_all _ fun ω => ?_
      dsimp only
      rw [redrawTest_sorted M _ hs']
      exact step_bad ha (redraw_order M _).2.1
  · rw [redraw_transition M hT _ hm' hb' hs' k,← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((redrawTest_integrable M _ hm hb k).const_mul _) ?_
    · refine ae_of_all _ fun ω => ?_
      dsimp only [Pi.zero_apply,redrawStep]
      exact integral_nonneg fun _ => (oneMore_mem ha _ _).1
    · refine ae_of_all _ fun ω => ?_
      dsimp only
      rw [redrawTest_sorted M _ hs]
      exact step_oneMore ha (redraw_order M _).2.1

theorem redraw_uncleared_tail (hT : M.T = 1) (ha : a ∈ Ioo (0:ℝ) 1) (m : ℕ) :
    (runLaw M.toSamplerData 0).real {ω | a ≤ (priorRedraw M).currentMass 0 ω (2*m)} ≤ (1-a^2)^m := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  | succ m ih =>
    rw [Nat.mul_succ,pow_succ']
    exact (redraw_two_step M hT ha _).trans (mul_le_mul_of_nonneg_left ih
      (by nlinarith [ha.1,ha.2]))


def redrawClears (a : ℝ) (ω : Noise M.toSamplerData 0) :=
  ∃ k, (priorRedraw M).currentMass 0 ω k < a

open Classical in
/-- First strict clearance in completed events, with zero fallback on non-hit. -/
def redrawHit (a : ℝ) (ω : Noise M.toSamplerData 0) : ℕ :=
  if h : redrawClears M a ω then Nat.find h else 0

theorem measurable_redrawHit (a : ℝ) : Measurable (redrawHit M a) := by
  classical
  let A := {ω | redrawClears M a ω}
  have hs (k) : MeasurableSet {ω | (priorRedraw M).currentMass 0 ω k < a} :=
    measurableSet_lt ((priorRedraw M).measurable_currentMass _ _) measurable_const
  have ha : MeasurableSet A := by
    unfold A redrawClears
    rw [ofPred_exists]
    exact MeasurableSet.iUnion hs
  have hf : Measurable (fun ω : A => Nat.find (show redrawClears M a ω.val from ω.property)) := by
    apply measurable_find
    exact fun k => measurable_subtype_coe (hs k)
  exact Measurable.dite hf measurable_const ha

theorem lt_redrawHit_iff (a : ℝ) (ω : Noise M.toSamplerData 0)
    (h : redrawClears M a ω) (k : ℕ) :
    k < redrawHit M a ω ↔ a ≤ (priorRedraw M).currentMass 0 ω k := by
  classical
  rw [redrawHit,dite_eq_left h]
  constructor
  · exact fun hk => not_lt.mp (Nat.find_min h hk)
  · exact fun hk => lt_of_not_ge fun hu =>
      hk.not_gt (((priorRedraw M).antitone_currentMass _ ω hu).trans_lt (Nat.find_spec h))

theorem redrawHit_finite (hT : M.T = 1) (ha : a ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ ω ∂runLaw M.toSamplerData 0, redrawClears M a ω := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 1-a^2 by nlinarith [ha.1,ha.2]) (by nlinarith [ha.1]))
  refine Eventually.of_forall fun m => (measureReal_mono ?_).trans (redraw_uncleared_tail M hT ha m)
  exact fun _ h => not_lt.mp fun hh => h ⟨2*m,hh⟩

theorem redrawHit_tail (hT : M.T = 1) (ha : a ∈ Ioo (0:ℝ) 1) (m : ℕ) :
    (runLaw M.toSamplerData 0).real {ω | 2*m < redrawHit M a ω} ≤ (1-a^2)^m := by
  refine (measureReal_mono ?_).trans (redraw_uncleared_tail M hT ha m)
  intro ω h
  by_cases he : redrawClears M a ω
  · exact (lt_redrawHit_iff M a ω he _).mp h
  · exact not_lt.mp fun hh => he ⟨2*m,hh⟩

end ParticleReview
