module

public import ParticleGateCloud

/-! # Finite mixtures fail even at the two available parent labels

Close to the point 1/4 from below, compare which fixed kernels have a
forward atom. Some subset of the menu occurs arbitrarily close to 1/4
on sets of positive measure. Fix a first seed of that kind, then choose
the second much closer to 1/4. The covariance gate allows the first
forward step and refuses the second. Nonnegative weights chosen before
the parent draw must preserve the same forward support at both seeds. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
open scoped ENNReal
namespace ParticleReview.Gate.Supports
open Menu Mix.Covariance

private theorem interval_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < unitDraw (Ioo a b) := by
  rw [unitDraw,Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left
    (Ioo_subset_Ioo ha hb),Real.volume_Ioo,ENNReal.ofReal_pos]
  exact sub_pos.mpr hab

/-- Approach 1/4 from below, avoiding any prior-null set of seeds. -/
private def nearQuarter : Filter ℝ := ae unitDraw ⊓ 𝓝[<] (1/4:ℝ)

private theorem nearQuarter_neBot : nearQuarter.NeBot := by
  apply inf_neBot_iff.mpr
  intro A hA B hB
  obtain ⟨u,hu,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hB
  by_contra he
  have hz : Ioo (max u 0) (1/4:ℝ) ⊆ Aᶜ := by
    intro a ha ha'
    exact he ⟨a,ha',hs ⟨(le_max_left _ _).trans_lt ha.1,ha.2⟩⟩
  exact (interval_pos (le_max_right _ _) (max_lt hu (by norm_num)) (by norm_num)).ne'
    (measure_mono_null hz (mem_ae_iff.mp hA))

variable {τ : ℝ} (hτ : 0 < τ)

def forwardTest (p : Shape) (a : ℝ) := (1 + 2 * (p 0 : ℝ)) * (2*a + 1/2)^2

/-- The normalized variance vanishes quadratically in the distance
between the seeds, whereas the forward displacement approaches the
unit radius linearly. -/
private theorem quarter_gap {a : ℝ} (ha : a ∈ Ioo (1/8:ℝ) (1/4)) (ht : 1/4 - a < τ) :
    forwardTest (fitted hτ a (1/4)) a < 1 ∧ 1 < forwardTest (fitted hτ a (1/4)) (1/4) := by
  let d := 1/4 - a
  let v := (x a - x (1/4))^2 / 4
  have hd : 0 < d := sub_pos.mpr ha.2
  have hv : 0 < v := by
    have hx : x a < x (1/4) := by
      unfold x
      nlinarith [ha.1,ha.2]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne)) (by norm_num)
  have hvd : v ≤ d^2 := by
    rw [show v = d^2 * (a + 1/4)^2 by unfold v d x; ring]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [ha.1,ha.2])
  have hpd : v/(τ+v) < d := by
    rw [div_lt_iff₀ (by positivity)]
    rw [sq] at hvd
    exact hvd.trans_lt (mul_lt_mul_of_pos_left (lt_add_of_lt_of_nonneg ht hv.le) hd)
  have hd' : d < 1/8 := by unfold d; linarith [ha.1]
  unfold forwardTest
  rw [fitted_first]
  change (1 + 2 * (v/(τ+v))) * (2*a + 1/2)^2 < 1 ∧
    1 < (1 + 2 * (v/(τ+v))) * (2*(1/4) + 1/2)^2
  constructor
  · rw [show 2*a + 1/2 = 1 - 2*d by unfold d; ring]
    have hs : (1-2*d)^2 ≤ 1-2*d := by nlinarith
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
    have h := mul_lt_mul_of_pos_right hpd (show 0 < 1-2*d by linarith)
    nlinarith only [h,sq_nonneg d]
  · linarith only [div_pos hv (add_pos hτ hv)]

variable {ι : Type*} [Fintype ι] (K : ι → Kernel ℝ ℝ)

/-- An explicit event concerning just the two surviving states. -/
def splitPairs : Set (ℝ × ℝ) :=
  {w | w.1 ∈ Ioo (1/8:ℝ) (1/4) ∧ w.2 ∈ Ioo w.1 (1/4) ∧
    (∀ j, 0 < K j w.1 {w.1+1/2} ↔ 0 < K j w.2 {w.2+1/2}) ∧
    forwardTest (fitted hτ w.1 w.2) w.1 < 1 ∧ 1 < forwardTest (fitted hτ w.1 w.2) w.2}

theorem splitPairs_pos : 0 < (unitDraw.prod unitDraw) (splitPairs hτ K) := by
  classical
  have : nearQuarter.NeBot := nearQuarter_neBot
  let A := fun a : ℝ => {j | 0 < K j a {a+1/2}}
  have h : ∃ᶠ a in nearQuarter, ∃ S : Set ι, A a = S :=
    Frequently.of_forall fun a => ⟨_,rfl⟩
  obtain ⟨S,hS⟩ := frequently_exists.mp h
  apply pos_of_ne_zero
  intro hz
  have he := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp hz)
  have hn : ∀ᶠ a in nearQuarter, a ∈ Ioo (1/8:ℝ) (1/4) ∧ 1/4 - a < τ := by
    refine Eventually.filter_mono (show nearQuarter ≤ 𝓝[<] (1/4:ℝ) from inf_le_right) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1/8:ℝ) < 1/4),
      Ioo_mem_nhdsLT (show 1/4-τ < 1/4 by linarith)] with a ha ht
    exact ⟨ha,by linarith [ht.1]⟩
  obtain ⟨a,hc,⟨ha,ht⟩,hae⟩ := (hS.and_eventually
    (hn.and (he.filter_mono (show nearQuarter ≤ ae unitDraw from inf_le_left)))).exists
  obtain ⟨hl,hr⟩ := quarter_gap hτ ha ht
  have hu : Continuous (fun b => forwardTest (fitted hτ a b) a) := by
    unfold forwardTest
    simp_rw [fitted_first]
    unfold x
    fun_prop (disch := intros; positivity)
  have hv : Continuous (fun b => forwardTest (fitted hτ a b) b) := by
    unfold forwardTest
    simp_rw [fitted_first]
    unfold x
    fun_prop (disch := intros; positivity)
  have hg : ∀ᶠ b in nearQuarter, b ∈ Ioo a (1/4) ∧
      forwardTest (fitted hτ a b) a < 1 ∧ 1 < forwardTest (fitted hτ a b) b := by
    refine Eventually.filter_mono (show nearQuarter ≤ 𝓝[<] (1/4:ℝ) from inf_le_right) ?_
    exact (show ∀ᶠ b in 𝓝[<] (1/4:ℝ), b ∈ Ioo a (1/4) from Ioo_mem_nhdsLT ha.2).and
      (((hu.continuousAt.eventually (gt_mem_nhds hl)).and
        (hv.continuousAt.eventually (lt_mem_nhds hr))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨b,hb,⟨hab,hu',hv'⟩,hbad⟩ := (hS.and_eventually
    (hg.and (hae.filter_mono (show nearQuarter ≤ ae unitDraw from inf_le_left)))).exists
  exact hbad ⟨ha,hab,fun j => Set.ext_iff.mp (hc.trans hb.symm) j,hu',hv'⟩

private theorem measurable_splitPairs (hK : ∀ j, IsMarkovKernel (K j)) :
    MeasurableSet (splitPairs hτ K) := by
  have hm (j) : Measurable (fun a => K j a {a+1/2}) := by
    let := hK j
    have hh : MeasurableSet {w : ℝ × ℝ | w.2 = w.1 + 1/2} :=
      measurableSet_eq_fun measurable_snd (measurable_fst.add_const _)
    exact Kernel.measurable_kernel_prodMk_left (κ := K j) hh
  have hc : Measurable (fun w : ℝ × ℝ => (fitted hτ w.1 w.2 0 : ℝ)) := by
    simp_rw [fitted_first]
    unfold x
    fun_prop
  rw [splitPairs,ofPred_and,ofPred_and,ofPred_and,ofPred_and,ofPred_forall]
  refine (measurable_fst measurableSet_Ioo).inter (MeasurableSet.inter ?_
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))
  · exact (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  · exact MeasurableSet.iInter fun j =>
      (measurableSet_lt measurable_const ((hm j).comp measurable_fst)).iff
        (measurableSet_lt measurable_const ((hm j).comp measurable_snd))
  · apply measurableSet_lt _ measurable_const
    unfold forwardTest
    fun_prop
  · apply measurableSet_lt measurable_const
    unfold forwardTest
    fun_prop

private theorem seed_pair {a b : ℝ} (hab : (a,b) ∈ splitPairs hτ K)
    (w : ι → ℝ≥0∞)
    (ha : 0 < move (fitted hτ a b) a {a+1/2} ↔ 0 < (∑ j, w j • K j a) {a+1/2})
    (hb : 0 < move (fitted hτ a b) b {b+1/2} ↔ 0 < (∑ j, w j • K j b) {b+1/2}) : False := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hab
  have haa : a ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith [h₁.1],by linarith [h₁.2]⟩
  have hbb : b ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith [h₁.1,h₂.1],by linarith [h₂.2]⟩
  have hp := ha.mp ((atom_pos _ haa).mpr h₄)
  refine (not_lt.mpr h₅.le) ((atom_pos _ hbb).mp (hb.mpr ?_))
  rw [Measure.finsetSum_apply,Finset.sum_pos_iff_of_nonneg (fun _ _ => zero_le)] at hp ⊢
  obtain ⟨j,hj,h⟩ := hp
  refine ⟨j,hj,?_⟩
  simp only [Measure.smul_apply,smul_eq_mul,pos_iff_ne_zero,ne_eq,mul_eq_zero,not_or] at h ⊢
  exact ⟨h.1,((h₃ j).mp (pos_of_ne_zero h.2)).ne'⟩

/-- Rank for the uniform prior ordered by increasing score on its support. -/
def rank (a : ℝ) := 1-a

private theorem first_deleted {X : Label 1 → ℝ} (ha : X 0 < X 1) (hb : X 1 < X 2)
    (o : OrderCode 1) : victimRank rank X o = 0 := by
  classical
  let σ := decodeOrder 1 o
  let f := fun i => 1 - rank (X (σ i))
  let ties := Finset.univ.filter (fun i => f i = Finset.univ.inf' Finset.univ_nonempty f)
  have hne : ties.Nonempty := by
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,he.symm⟩⟩
  have hmin : f (ties.min' hne) = Finset.univ.inf' Finset.univ_nonempty f :=
    (Finset.mem_filter.mp (Finset.min'_mem ties hne)).2
  have hm := hmin.trans_le (Finset.inf'_le f (Finset.mem_univ (σ.symm 0)))
  simp only [f,rank,sub_sub_cancel,Equiv.apply_symm_apply] at hm
  change σ (ties.min' hne) = 0
  generalize σ (ties.min' hne) = i at hm ⊢
  fin_cases i
  · rfl
  · exact (not_le.mpr ha hm).elim
  · exact (not_le.mpr (ha.trans hb) hm).elim

/-- A finite menu fails with positive probability even when the two
surviving labels are the only seeds to be checked. All comparisons
are on forward atoms that pass the strict cut. The coefficients can
depend on the whole observed cloud and the current order. -/
theorem no_seed_mixture (hK : ∀ j, IsMarkovKernel (K j)) :
    ∃ A : Set (Label 1 → ℝ), MeasurableSet A ∧ 0 < Measure.pi (fun _ => unitDraw) A ∧
      ∀ X ∈ A, ∀ o : OrderCode 1,
        let v := victimRank rank X o
        let p := shape hτ (fun j => physicalMean rank (features x (fun _ => 0) j) X o)
        (∀ i, i ≠ v → rank (X i + 1/2) < rank (X v)) ∧
        ¬ ∃ w : ι → ℝ≥0∞, ∀ i, i ≠ v →
          (0 < move p (X i) {X i + 1/2} ↔ 0 < (∑ j, w j • K j (X i)) {X i + 1/2}) := by
  have hp : MeasurePreserving (fun X : Label 1 → ℝ => (X 0,X 1,X 2))
      (Measure.pi (fun _ => unitDraw)) (unitDraw.prod (unitDraw.prod unitDraw)) := by
    have h := ((MeasurePreserving.id unitDraw).prod (measurePreserving_finTwoArrow unitDraw)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (2+1) => unitDraw) 0)
    convert h using 1
    funext X
    change (X 0,X 1,X 2) = (X 0,X ((0 : Fin 3).succAbove 0),X ((0 : Fin 3).succAbove 1))
    rw [Fin.succAbove_zero]
    rfl
  have hm := (measurableSet_Ioo (a := (0:ℝ)) (b := 1/8)).prod (measurable_splitPairs hτ K hK)
  refine ⟨_,hp.measurable hm,?_,?_⟩
  · rw [hp.measure_preimage hm.nullMeasurableSet,Measure.prod_prod]
    exact ENNReal.mul_pos (interval_pos le_rfl (by norm_num) (by norm_num)).ne'
      (splitPairs_pos hτ K).ne'
  · intro X hX o
    change X 0 ∈ Ioo (0:ℝ) (1/8) ∧ (X 1,X 2) ∈ splitPairs hτ K at hX
    have ha : X 0 < X 1 := hX.1.2.trans hX.2.1.1
    have hb : X 1 < X 2 := hX.2.2.1.1
    dsimp only
    rw [physical_fitted,first_deleted ha hb o,Fin.succAbove_zero]
    constructor
    · intro i hi
      unfold rank
      fin_cases i
      · exact (hi rfl).elim
      · change 1 - (X 1 + 1/2) < 1 - X 0
        linarith
      · change 1 - (X 2 + 1/2) < 1 - X 0
        linarith
    · rintro ⟨w,hw⟩
      exact seed_pair hτ K hX.2 w (hw 1 (by decide)) (hw 2 (by decide))

end ParticleReview.Gate.Supports
