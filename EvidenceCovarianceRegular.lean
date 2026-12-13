module

public import XiCovariance
public import InitialObservationCLT
public import EvidenceCentre

/-! # Bounded Borel evidence covariance projections (G5.58 and G5.60) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace NestedSampling
variable {d : ℕ}

namespace EvidenceBounds

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

structure BB (f : A → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C : ℝ, ∀ y, |f y| ≤ C

theorem BB.const (c : ℝ) : BB (fun _ : A => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem BB.comp {f : A → ℝ} (hf : BB f) {g : B → A} (hg : Measurable g) :
    BB (fun y => f (g y)) :=
  ⟨hf.meas.comp hg, _, fun y => hf.bound.choose_spec (g y)⟩

theorem BB.mul {f g : A → ℝ} (hf : BB f) (hg : BB g) :
    BB (fun y => f y * g y) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  refine ⟨hf.meas.mul hg.meas, C*D, fun y => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC y) (hD y) (abs_nonneg _) ((abs_nonneg _).trans (hC y))

theorem BB.add {f g : A → ℝ} (hf : BB f) (hg : BB g) :
    BB (fun y => f y + g y) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  exact ⟨hf.meas.add hg.meas, C+D, fun y => (abs_add_le _ _).trans (add_le_add (hC y) (hD y))⟩

theorem BB.sub {f g : A → ℝ} (hf : BB f) (hg : BB g) :
    BB (fun y => f y - g y) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  exact ⟨hf.meas.sub hg.meas, C+D, fun y => (abs_sub _ _).trans (add_le_add (hC y) (hD y))⟩

theorem BB.mask {f : A → ℝ} (hf : BB f) {S : Set A} (hS : MeasurableSet S) :
    BB (S.indicator f) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨hf.meas.indicator hS, C, fun y => ?_⟩
  by_cases h : y ∈ S
  · simpa [h] using hC y
  · simpa [h] using (abs_nonneg _).trans (hC y)

theorem BB.integral (μ : Measure B) [IsFiniteMeasure μ] {f : A × B → ℝ}
    (hf : BB f) : BB (fun y => ∫ x, f (y,x) ∂μ) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨hf.meas.stronglyMeasurable.integral_prod_right'.measurable, C * μ.real univ, fun y => ?_⟩
  simpa [mul_comm] using norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => f (y,x)) (C := C) (ae_of_all _ fun x => hC (y,x))

theorem BB.cut (M : Model d) {f : A × Point d → ℝ} (hf : BB f)
    {t : A → ℝ} (ht : Measurable t) :
    BB (fun p : A × Point d => cutTest M (r (t p.1)) (fun x => f (p.1,x)) p.2) := by
  let S := {p : A × Point d | M.mass p.2 < r (t p.1)}
  have hS : MeasurableSet S := measurableSet_lt (M.measurable_mass.comp measurable_snd)
    (Real.measurable_exp.comp (ht.comp measurable_fst).neg)
  exact hf.mask hS

theorem BB.fluid (M : Model d) {f : A × Point d → ℝ} (hf : BB f)
    {t : A → ℝ} (ht : Measurable t) {H : ℝ} (hb : ∀ y, t y ≤ H) :
    BB (fun y => fluidLiveMean M (t y) (fun x => f (y,x))) := by
  have hi : BB (fun y => (r (t y))⁻¹) := by
    refine ⟨(Real.measurable_exp.comp ht.neg).inv, Real.exp H, fun y => ?_⟩
    rw [r, Real.exp_neg, inv_inv, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (hb y)
  simp only [fluidLiveMean, div_eq_mul_inv]
  exact ((hf.cut M ht).integral M.prior).mul hi


variable (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ B : ℝ, ∀ x, |g x| ≤ B) → tau M a g = M.massAngularTrace m a g)
include hm hτ

/-- Joint measurability and a uniform bound for the backward response to a
bounded Borel family of terminal tests. -/
theorem response {s t : A → ℝ} (hs : Measurable s) (ht : Measurable t)
    (hs0 : ∀ y, 0 ≤ s y) {H : ℝ} (htH : ∀ y, t y ≤ H)
    {f : A → Point d → ℝ} (hf : BB (Function.uncurry f)) :
    BB (fun p : A × Point d => backward M (s p.1) (t p.1) (f p.1) p.2) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨measurable_backward_param M hm hτ (hs.comp measurable_fst)
    (ht.comp measurable_fst) (fun y => hs0 y.1) measurable_snd
    (f := fun p => f p.1) (hf.meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (fun p x => hC (p.1,x)), ?_⟩
  have hunit (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) : tau M a (fun _ => 1) = 1 :=
    (hτ ⟨a, ha⟩ _ measurable_const ⟨1, fun _ => by norm_num⟩).trans (M.massAngularTrace_one hm _)
  let g (k : ℕ) := C * ((2 * H) ^ k / k.factorial)
  have hg : Summable g := (Real.summable_pow_div_factorial _).mul_left C
  refine ⟨max C (∑' k, g k), ?_⟩
  rintro ⟨y,x⟩
  by_cases hst : s y ≤ t y
  · refine le_max_of_le_right (tsum_of_norm_bounded
      (f := fun k => backwardTerm M (t y) (f y) k (s y) x) hg.hasSum (fun k => ?_))
    apply (abs_backwardTerm_le_of_surface_unit M hunit (hs0 y) hst
      (f := f y) (fun z => hC (y,z)) k x).trans
    apply mul_le_mul_of_nonneg_left _ ((abs_nonneg _).trans (hC (y,x)))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith)
      (by linarith [hs0 y, htH y]) _) (by positivity)
  · rw [backward_eq_of_le M (le_of_not_ge hst)]
    exact le_max_of_le_left (hC (y,x))

theorem kernel {t v : A → ℝ} (ht : Measurable t) (hv : Measurable v)
    {H : ℝ} (htH : ∀ y, t y ≤ H) (hvH : ∀ y, v y ≤ H)
    {f g : A → Point d → ℝ} (hf : BB (Function.uncurry f)) (hg : BB (Function.uncurry g)) :
    BB (fun y => xiCov M (t y) (f y) (v y) (g y)) := by
  have hU := response M hm hτ (s := fun _ => 0) measurable_const ht (fun _ => le_rfl) htH hf
  have hV := response M hm hτ (s := fun _ => 0) measurable_const hv (fun _ => le_rfl) hvH hg
  unfold xiCov
  refine BB.add (((hU.mul hV).integral M.prior).sub
    ((hU.integral M.prior).mul (hV.integral M.prior))) ?_
  let s (p : A × ℝ) := max 0 (min H p.2)
  have hs : Measurable s := measurable_const.max (measurable_const.min measurable_snd)
  have h0 p : 0 ≤ s p := le_max_left _ _
  have hb p : s p ≤ max 0 H := max_le_max le_rfl (min_le_left _ _)
  have hu := response M hm hτ hs (ht.comp measurable_fst) h0 (fun p => htH p.1)
    (f := fun p => f p.1) (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hw := response M hm hτ hs (hv.comp measurable_fst) h0 (fun p => hvH p.1)
    (f := fun p => g p.1) (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  let K (p : A × ℝ) := testCov (fluidLiveMean M (s p))
    (backward M (s p) (t p.1) (f p.1)) (backward M (s p) (v p.1) (g p.1))
  have hK : BB K := ((hu.mul hw).fluid M hs hb).sub ((hu.fluid M hs hb).mul (hw.fluid M hs hb))
  let S := {p : A × ℝ | p.2 ∈ Ioo 0 (min (t p.1) (v p.1))}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((ht.min hv).comp measurable_fst))
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) H)) := by
    constructor
    simp [Real.volume_Ioo]
  convert (hK.mask hS).integral (volume.restrict (Ioo (0:ℝ) H)) using 1
  funext y
  change _ = ∫ z in Ioo 0 H, (Ioo 0 (min (t y) (v y))).indicator (fun z => K (y,z)) z
  have hsub : Ioo 0 (min (t y) (v y)) ⊆ Ioo 0 H :=
    Ioo_subset_Ioo le_rfl ((min_le_left _ _).trans (htH y))
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  have he : s (y,z) = z := by
    simp only [s, min_eq_right (hsub hz).2.le, max_eq_right hz.1.le]
  simp only [K,he]


omit hm hτ in
theorem likelihood : BB M.likelihood :=
  ⟨M.toSamplerData.likelihood_measurable, 1, fun x => by
    rw [abs_of_pos (M.likelihood_pos x)]
    exact M.likelihood_le_one x⟩

theorem trace {t : A → ℝ} (ht : Measurable t) (h0 : ∀ y, 0 < t y) :
    BB (fun y => tau M (r (t y)) M.likelihood) := by
  let a (y : A) : Ioo (0 : ℝ) 1 :=
    ⟨r (t y), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (h0 y))⟩
  have ha : Measurable a := (Real.measurable_exp.comp ht.neg).subtype_mk
  have h := likelihood M
  refine ⟨?_, h.bound.choose, fun y => ?_⟩
  · convert M.measurable_massAngularTrace hm ha
      (f := fun _ => M.likelihood) (h.meas.comp measurable_snd) using 1
    exact funext fun y => hτ (a y) _ h.meas h.bound
  · have hu : tau M (a y) (fun _ => 1) = 1 :=
      (hτ _ _ measurable_const ⟨1, fun _ => by norm_num⟩).trans (M.massAngularTrace_one hm _)
    exact abs_tau_le_of_unit M hu h.bound.choose_spec


private theorem integrand {s : A → ℝ} (hs : Measurable s) (h0 : ∀ y, 0 < s y)
    (X : A → ℝ → (Point d → ℝ) → ℝ)
    (hk : ∀ f : A → Point d → ℝ, BB (Function.uncurry f) →
      BB (fun y => X y (s y) (f y))) :
    BB (fun y => evidenceIntegrand M (X y) (s y)) := by
  have hr : BB (fun y => r (s y)) := by
    refine ⟨Real.measurable_exp.comp hs.neg, 1, fun y => ?_⟩
    rw [r, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h0 y).le)
  have hL : BB (Function.uncurry (fun _ : A => M.likelihood)) :=
    (likelihood M).comp measurable_snd
  simp only [evidenceIntegrand, liveProjection, (h0 _).ne', ite_false]
  exact hr.mul ((hk _ hL).sub
    ((hk (fun y => cutTest M (r (s y)) M.likelihood) (hL.cut M hs)).sub
      ((trace M hm hτ hs h0).mul (hk (fun y => cutTest M (r (s y)) (fun _ => 1))
        ((BB.const (A := A × Point d) 1).cut M hs)))))

private def time (v s : ℝ) := if s ∈ Ioo 0 v then s else 1

omit hm hτ in
private theorem time_meas (v : ℝ) : Measurable (time v) :=
  Measurable.ite measurableSet_Ioo measurable_id measurable_const

omit hm hτ in
private theorem time_pos (v s : ℝ) : 0 < time v s := by
  unfold time
  split
  · exact ‹s ∈ Ioo 0 v›.1
  · exact zero_lt_one

omit hm hτ in
private theorem time_le (v s : ℝ) : time v s ≤ max v 1 := by
  unfold time
  split
  · exact le_max_of_le_left ‹s ∈ Ioo 0 v›.2.le
  · exact le_max_right _ _

omit hm hτ in
private theorem integrable_time {v : ℝ} {f : ℝ → ℝ}
    (hf : BB (fun s => f (time v s))) : IntegrableOn f (Ioo 0 v) := by
  obtain ⟨C,hC⟩ := hf.bound
  apply IntegrableOn.congr_fun (f := fun s => f (time v s)) _ _ measurableSet_Ioo
  · exact IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hf.meas.aestronglyMeasurable C
      (ae_of_all _ hC)
  · intro s hs
    simp [time, hs]

/-- The inner evidence field of covarianceRegular, for every bounded Borel
first argument, including fixed tests with jumps. -/
theorem inner_evidence (t v : ℝ) {f : Point d → ℝ} (hf : Measurable f)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    IntegrableOn (evidenceIntegrand M (xiCov M t f)) (Ioo 0 v) := by
  apply integrable_time
  apply integrand M hm hτ (time_meas v) (time_pos v) (fun _ => xiCov M t f)
  intro g hg
  exact kernel M hm hτ (t := fun _ => t) measurable_const (time_meas v)
    (fun _ => le_max_left t (max v 1)) (fun s => le_max_of_le_right (time_le v s))
    (f := fun _ => f) ((show BB f from ⟨hf,bf⟩).comp measurable_snd) hg


private theorem project {k l : ℕ} (F : Tests M k l) {t : A → ℝ}
    (ht : Measurable t) {H : ℝ} (htH : ∀ y, t y ≤ H)
    {f : A → Point d → ℝ} (hf : BB (Function.uncurry f)) (v : ℝ) (c : Coord k l) :
    BB (fun y => projectField M F (xiCov M (t y) (f y)) v c) := by
  have fix (u : ℝ) (g : Point d → ℝ) (hg : BB g) :
      BB (fun y => xiCov M (t y) (f y) u g) :=
    kernel M hm hτ ht (v := fun _ => u) measurable_const
      (fun y => (htH y).trans (le_max_left _ u)) (fun _ => le_max_right _ _)
      hf (g := fun _ => g) (hg.comp measurable_snd)
  have cut (g : Point d → ℝ) (hg : BB g) : BB (cutTest M (r v) g) :=
    hg.mask (measurableSet_lt M.measurable_mass measurable_const)
  have base (i : Fin l) : BB (F.base i) := ⟨(F.continuous_base i).measurable, F.bounded_base i⟩
  have hone := fix v _ (cut _ (BB.const 1))
  cases c with
  | record i =>
    have h := F.record_measurable_bounded i
    exact fix v _ ⟨h.1,h.2⟩
  | cut i => exact fix v _ (cut _ (base i))
  | current | revealed => exact (BB.const _).mul hone
  | currentClock | revealedClock => exact hone
  | live i =>
    by_cases h : v = 0
    · simp only [projectField, liveProjection, h, ite_true]
      exact fix 0 _ (base i)
    · simp only [projectField, liveProjection, h, ite_false]
      exact (fix v _ (cut _ (base i))).sub ((BB.const _).mul hone)
  | evidence =>
    simp only [projectField]
    refine ((BB.const _).mul (fix v _ (likelihood M))).add ?_
    let X (p : A × ℝ) := xiCov M (t p.1) (f p.1)
    have hi := integrand M hm hτ ((time_meas v).comp measurable_snd)
      (fun p : A × ℝ => time_pos v p.2) X (fun g hg =>
        kernel M hm hτ (ht.comp measurable_fst) ((time_meas v).comp measurable_snd)
          (fun p => (htH p.1).trans (le_max_left _ (max v 1)))
          (fun p => le_max_of_le_right (time_le v p.2))
          (f := fun p => f p.1)
          (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) hg)
    have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) v)) := by
      constructor
      simp [Real.volume_Ioo]
    convert hi.integral (volume.restrict (Ioo (0:ℝ) v)) using 1
    funext y
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    simp [X, time, hs]

/-- The outer evidence field of covarianceRegular, including the double
integral against the second evidence projection in G5.60. -/
theorem outer_evidence {k l : ℕ} (F : Tests M k l) (t v : ℝ) (c : Coord k l) :
    IntegrableOn (evidenceIntegrand M (fun u f => projectField M F (xiCov M u f) v c))
      (Ioo 0 t) := by
  apply integrable_time
  apply integrand M hm hτ (time_meas t) (time_pos t)
    (fun _ u f => projectField M F (xiCov M u f) v c)
  exact fun _ hf => project M hm hτ F (time_meas t) (time_le t) hf v c

end EvidenceBounds
end NestedSampling
