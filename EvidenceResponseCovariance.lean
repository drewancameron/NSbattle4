module

public import EvidenceCovarianceRegular
public import ShellChartGluing

/-! # The evidence/evidence entry of the Gram covariance (G5.57–60) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
open EvidenceBounds
variable {d m n : ℕ}

/-- The uncentred response of the first representation in G5.56. -/
def projectedEvidenceResponse (M : Model d) (s t : ℝ) (x : Point d) : ℝ :=
  r t * backward M s t M.likelihood x +
    ∫ u in Ioo s t, r u * (backward M s u M.likelihood x -
      backward M s u (cutTest M (r u) M.likelihood) x +
      tau M (r u) M.likelihood * backward M s u (cutTest M (r u) (fun _ => 1)) x)

/-- G5.58 acting on one marked record/live pair. -/
def markedIntegrand (M : Model d) (φ : Point d → ℝ)
    (X : ℝ → (Point d → ℝ) → ℝ) (s : ℝ) : ℝ :=
  r s * (X s φ - liveProjection M X s φ)

def markedProjection (M : Model d) (φ : Point d → ℝ)
    (X : ℝ → (Point d → ℝ) → ℝ) (t : ℝ) : ℝ :=
  r t * X t φ + ∫ u in Ioo 0 t, markedIntegrand M φ X u

/-- Applying the projection in both slots retains the full two-time covariance. -/
def markedLimitCov (M : Model d) (t : ℝ) (φ : Point d → ℝ) (v : ℝ) (ψ : Point d → ℝ) : ℝ :=
  markedProjection M φ (fun u f => markedProjection M ψ (xiCov M u f) v) t

/-- The uncentred response of the first representation in G5.56. -/
def projectedMarkedResponse (M : Model d) (φ : Point d → ℝ) (s t : ℝ) (x : Point d) : ℝ :=
  r t * backward M s t φ x +
    ∫ u in Ioo s t, r u * (backward M s u φ x -
      backward M s u (cutTest M (r u) φ) x +
      tau M (r u) φ * backward M s u (cutTest M (r u) (fun _ => 1)) x)

namespace EvidenceGram

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

private theorem intBB {f : A → ℝ} (hf : BB f) (μ : Measure A) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C,hC⟩ := hf.bound
  exact .of_bound hf.meas.aestronglyMeasurable C (ae_of_all _ hC)

private def slice (t u : ℝ) := if u ∈ Ioo 0 t then u else 1

private theorem slice_pos (t u : ℝ) : 0 < slice t u := by
  unfold slice
  split
  · exact ‹u ∈ Ioo 0 t›.1
  · exact one_pos

private theorem slice_meas (t : ℝ) : Measurable (slice t) :=
  measurable_id.ite measurableSet_Ioo measurable_const

variable (M : Model d)
private abbrev Space (d : ℕ) := ℝ × Point d

/-- The atom at zero always contributes. Other times contribute on the open triangle. -/
private def K (u : ℝ) (f : Point d → ℝ) (y : Space d) :=
  if y.1 = 0 ∨ y.1 < u then backward M (max 0 y.1) u f y.2 else 0

private theorem K_bb {u : A → ℝ} (hu : Measurable u) {H : ℝ} (hb : ∀ a, u a ≤ H)
    {f : A → Point d → ℝ} (hf : BB (Function.uncurry f)) :
    BB (fun p : A × Space d => K M (u p.1) (f p.1) p.2) := by
  obtain ⟨z,hz⟩ := M.minimum_zero
  have h := response M hz (fun a g _ _ => M.tau_eq_massAngularTrace hz a g)
    (s := fun p : A × ℝ => max 0 p.2) (measurable_const.max measurable_snd)
    (hu.comp measurable_fst) (fun p => le_max_left _ _) (fun p => hb p.1)
    (f := fun p => f p.1) (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  let S := {p : A × Space d | p.2.1 = 0 ∨ p.2.1 < u p.1}
  have hS : MeasurableSet S := (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
    measurable_const).union (measurableSet_lt (measurable_fst.comp measurable_snd)
      (hu.comp measurable_fst))
  convert (h.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))).mask hS using 1
  funext p
  simp [K, S, indicator]

private theorem fixed_bb (u : ℝ) {f : Point d → ℝ} (hf : BB f) : BB (K M u f) :=
  (K_bb M (u := fun _ : Unit => u) measurable_const (fun _ => le_rfl)
    (f := fun _ => f) (hf.comp measurable_snd)).comp ((measurable_const (a := ())).prodMk measurable_id)

private theorem trace_bb {u : A → ℝ} (hu : Measurable u) (h0 : ∀ y, 0 < u y)
    {φ : Point d → ℝ} (hφ : BB φ) : BB (fun y => tau M (r (u y)) φ) := by
  obtain ⟨z,hz⟩ := M.minimum_zero
  let a (y : A) : Ioo (0 : ℝ) 1 :=
    ⟨r (u y), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (h0 y))⟩
  have ha : Measurable a := (Real.measurable_exp.comp hu.neg).subtype_mk
  refine ⟨?_, hφ.bound.choose, fun y => ?_⟩
  · convert M.measurable_massAngularTrace hz ha
      (f := fun _ => φ) (hφ.meas.comp measurable_snd) using 1
    exact funext fun y => M.tau_eq_massAngularTrace hz (a y) _
  · have hu : tau M (a y) (fun _ => 1) = 1 :=
      (M.tau_eq_massAngularTrace hz (a y) _).trans (M.massAngularTrace_one hz _)
    exact abs_tau_le_of_unit M hu hφ.bound.choose_spec

private def J (φ : Point d → ℝ) (t u : ℝ) (y : Space d) :=
  markedIntegrand M φ (fun v f => K M v f y) (slice t u)

private theorem J_bb {φ : Point d → ℝ} (hφ : BB φ) (t : ℝ) : BB (Function.uncurry (J M φ t)) := by
  have h := slice_meas t
  have hb (u : ℝ) : slice t u ≤ max t 1 := by
    unfold slice
    split
    · exact le_max_of_le_left (show u ∈ Ioo 0 t from by assumption).2.le
    · exact le_max_right _ _
  have hL : BB (fun p : ℝ × Point d => φ p.2) := hφ.comp measurable_snd
  have hr : BB (fun u => r (slice t u)) := by
    refine ⟨Real.measurable_exp.comp h.neg, 1, fun u => ?_⟩
    rw [r, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (slice_pos _ _).le)
  have hτ := trace_bb M h (slice_pos t) hφ
  change BB (fun p : ℝ × Space d => J M φ t p.1 p.2)
  simp only [J, markedIntegrand, liveProjection, (slice_pos _ _).ne',
    ite_false]
  exact (hr.comp measurable_fst).mul ((K_bb M h hb (f := fun _ => φ) hL).sub
    ((K_bb M h hb (f := fun u => cutTest M (r (slice t u)) φ) (hL.cut M h)).sub
      ((hτ.comp measurable_fst).mul (K_bb M h hb
        (f := fun u => cutTest M (r (slice t u)) (fun _ => 1)) ((BB.const 1).cut M h)))))

private def E (φ : Point d → ℝ) (t : ℝ) (y : Space d) :=
  r t * K M t φ y + ∫ u in Ioo 0 t, J M φ t u y

private theorem E_bb {φ : Point d → ℝ} (hφ : BB φ) (t : ℝ) : BB (E M φ t) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) t)) := by constructor; simp [Real.volume_Ioo]
  exact ((BB.const _).mul (fixed_bb M t hφ)).add
    (((J_bb M hφ t).comp measurable_swap).integral (volume.restrict (Ioo (0:ℝ) t)))

private theorem commute {φ : Point d → ℝ} (hφ : BB φ) (μ : Measure (Space d)) [IsFiniteMeasure μ] {w : Space d → ℝ}
    (hw : BB w) (t : ℝ) (X : ℝ → (Point d → ℝ) → ℝ)
    (hx : ∀ u, u ≤ t → ∀ f, BB f → X u f = ∫ y, K M u f y * w y ∂μ) :
    markedProjection M φ X t = ∫ y, E M φ t y * w y ∂μ := by
  let ν := volume.restrict (Ioo (0:ℝ) t)
  have : IsFiniteMeasure ν := by constructor; simp [ν, Real.volume_Ioo]
  have hL := hφ
  have hb := (J_bb M hφ t).mul (hw.comp measurable_snd)
  have hi : Integrable (Function.uncurry (fun u y => J M φ t u y * w y)) (ν.prod μ) :=
    intBB hb _
  simp only [E, add_mul, mul_assoc, ← integral_mul_const]
  erw [integral_add (Integrable.const_mul (intBB ((fixed_bb M t hL).mul hw) μ) _)
    hi.integral_prod_right, ← integral_integral_swap hi, integral_const_mul]
  simp only [markedProjection, hx t le_rfl _ hL]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have cut {f : Point d → ℝ} (hf : BB f) : BB (cutTest M (r u) f) :=
    hf.mask (measurableSet_lt M.measurable_mass measurable_const)
  have int {f : Point d → ℝ} (hf : BB f) :=
    intBB ((fixed_bb M u hf).mul hw) μ
  simp only [J, slice, ite_eq_left hu, markedIntegrand, liveProjection, ite_eq_right hu.1.ne',
    mul_assoc, sub_mul, integral_const_mul, hx u hu.2.le _ hL, hx u hu.2.le _ (cut hL),
    hx u hu.2.le _ (cut (BB.const 1))]
  erw [integral_sub (int hL) ((int (cut hL)).sub ((int (cut (BB.const 1))).const_mul _)),
    integral_sub (int (cut hL)) ((int (cut (BB.const 1))).const_mul _), integral_const_mul]

private def gram (H : ℝ) (f g : Space d → ℝ) :=
  testCov (fun k => ∫ x, k x ∂M.prior) (fun x => f (0,x)) (fun x => g (0,x)) +
    ∫ s in Ioo 0 H, testCov (fluidLiveMean M s) (fun x => f (s,x)) (fun x => g (s,x))

private theorem symm (H : ℝ) (f g : Space d → ℝ) : gram M H f g = gram M H g f := by
  simp only [gram, testCov, mul_comm]

private def weight (H : ℝ) (g : Space d → ℝ) (y : Space d) :=
  if y.1 = 0 then g y - ∫ x, g (0,x) ∂M.prior
  else cutTest M (r (min H y.1))
    (fun x => g (y.1,x) - fluidLiveMean M (min H y.1) (fun z => g (y.1,z))) y.2 *
      (r (min H y.1))⁻¹

private theorem weight_bb (H : ℝ) {g : Space d → ℝ} (hg : BB g) :
    BB (weight M H g) := by
  have hs : Measurable (fun s : ℝ => min H s) := measurable_const.min measurable_id
  have hm := hg.fluid M hs (fun s => min_le_left _ _)
  have hi : BB (fun s : ℝ => (r (min H s))⁻¹) := by
    refine ⟨(Real.measurable_exp.comp hs.neg).inv, Real.exp H, fun s => ?_⟩
    rw [r, Real.exp_neg, inv_inv, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (min_le_left _ _)
  have ha := hg.sub (BB.const (∫ x, g (0,x) ∂M.prior))
  have hb := ((hg.sub (hm.comp measurable_fst)).cut M hs).mul (hi.comp measurable_fst)
  obtain ⟨a,ha'⟩ := ha.bound
  obtain ⟨b,hb'⟩ := hb.bound
  refine ⟨ha.meas.ite (measurableSet_eq_fun measurable_fst measurable_const) hb.meas,
    max a b, fun y => ?_⟩
  unfold weight
  split
  · exact le_max_of_le_left (ha' y)
  · exact le_max_of_le_right (hb' y)

private theorem section_bb {g : Space d → ℝ} (hg : BB g) (s : ℝ) :
    BB (fun x => g (s,x)) := hg.comp (measurable_const.prodMk measurable_id)

private theorem weight_integral (H : ℝ) {f g : Space d → ℝ} (hf : BB f) (hg : BB g) :
    gram M H f g =
      ∫ y, f y * weight M H g y ∂((Measure.dirac 0 + volume.restrict (Ioo 0 H)).prod M.prior) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) H)) := by constructor; simp [Real.volume_Ioo]
  have h := hf.mul (weight_bb M H hg)
  have hb := h.integral M.prior
  rw [integral_prod _ (intBB h _), integral_add_measure (intBB hb _) (intBB hb _),
    integral_dirac]
  unfold gram
  congr 1
  · simp only [weight, ite_true, mul_sub, testCov]
    rw [integral_sub (intBB ((section_bb hf 0).mul (section_bb hg 0)) _)
      ((intBB (section_bb hf 0) _).mul_const _), integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  let c := fluidLiveMean M s (fun z => g (s,z))
  have cut {k : Point d → ℝ} (hk : BB k) : BB (cutTest M (r s) k) :=
    hk.mask (measurableSet_lt M.measurable_mass measurable_const)
  have he (x : Point d) : f (s,x) * weight M H g (s,x) =
      (cutTest M (r s) (fun z => f (s,z) * g (s,z)) x -
       cutTest M (r s) (fun z => f (s,z)) x * c) * (r s)⁻¹ := by
    simp only [weight, ite_eq_right hs.1.ne', min_eq_right hs.2.le, cutTest, c]
    split <;> ring
  simp only [he, integral_mul_const]
  rw [integral_sub (intBB (cut ((section_bb hf s).mul (section_bb hg s))) _)
    ((intBB (cut (section_bb hf s)) _).mul_const _), integral_mul_const]
  simp only [c, testCov, fluidLiveMean, div_eq_mul_inv]
  ring

private theorem gram_project {φ : Point d → ℝ} (hφ : BB φ) (H t : ℝ) {g : Space d → ℝ} (hg : BB g)
    (X : ℝ → (Point d → ℝ) → ℝ)
    (hx : ∀ u, u ≤ t → ∀ f, BB f → X u f = gram M H (K M u f) g) :
    markedProjection M φ X t = gram M H (E M φ t) g := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) H)) := by constructor; simp [Real.volume_Ioo]
  rw [weight_integral M H (E_bb M hφ t) hg]
  exact commute M hφ _ (weight_bb M H hg) t X fun u hu f hf =>
    (hx u hu f hf).trans (weight_integral M H (fixed_bb M u hf) hg)

private theorem reduce {H t v : ℝ} (ht : t ≤ H) (_hv : v ≤ H)
    (f g : Space d → ℝ) (a b : ℝ → Point d → ℝ)
    (hf : ∀ s, 0 ≤ s → ∀ x, f (s,x) = if s = 0 ∨ s < t then a s x else 0)
    (hg : ∀ s, 0 ≤ s → ∀ x, g (s,x) = if s = 0 ∨ s < v then b s x else 0) :
    gram M H f g = testCov (fun k => ∫ x, k x ∂M.prior) (a 0) (b 0) +
      ∫ s in Ioo 0 (min t v), testCov (fluidLiveMean M s) (a s) (b s) := by
  unfold gram
  congr 1
  · simp [hf 0 le_rfl, hg 0 le_rfl]
  have hsub : Ioo 0 (min t v) ⊆ Ioo 0 H :=
    Ioo_subset_Ioo le_rfl ((min_le_left _ _).trans ht)
  rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  by_cases h1 : s < t <;> by_cases h2 : s < v <;>
    simp [hf s hs.1.le, hg s hs.1.le, hs.1.ne', indicator, hs.1, lt_min_iff, h1, h2,
      testCov, fluidLiveMean, cutTest]

private theorem K_eq (t : ℝ) (f : Point d → ℝ) (s : ℝ) (hs : 0 ≤ s) (x : Point d) :
    K M t f (s,x) = if s = 0 ∨ s < t then backward M s t f x else 0 := by
  simp [K, max_eq_right hs]

private theorem E_eq (φ : Point d → ℝ) (t : ℝ) (s : ℝ) (hs : 0 ≤ s) (x : Point d) :
    E M φ t (s,x) = if s = 0 ∨ s < t then projectedMarkedResponse M φ s t x else 0 := by
  let A (u : ℝ) := r u * (backward M s u φ x -
      backward M s u (cutTest M (r u) φ) x +
      tau M (r u) φ * backward M s u (cutTest M (r u) (fun _ => 1)) x)
  have he : (∫ u in Ioo 0 t, J M φ t u (s,x)) = ∫ u in Ioo s t, A u := by
    have hsub : Ioo s t ⊆ Ioo 0 t := Ioo_subset_Ioo hs le_rfl
    rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    by_cases hsu : s < u
    · simp [J, slice, hu, markedIntegrand, liveProjection, hu.1.ne', K_eq M _ _ s hs,
        hsu, indicator, hu.2, A]
      ring_nf
      exact Or.inl trivial
    · have hne : s ≠ 0 := by rintro rfl; exact hsu hu.1
      simp [J, slice, hu, markedIntegrand, liveProjection, hu.1.ne', K_eq M _ _ s hs,
        hsu, indicator, hne]
  rw [E, he, K_eq M _ _ s hs]
  split
  · rfl
  · have hst : t ≤ s := le_of_not_gt (fun h => by tauto)
    simp [Ioo_eq_empty_of_le hst]

end EvidenceGram

open EvidenceGram in
/-- G5.58–60, after centering the backward responses at their source times.
The time-zero term is present even for a zero terminal time. -/
theorem markedLimitCov_projected (M : Model d) {φ ψ : Point d → ℝ}
    (hφ : BB φ) (hψ : BB ψ) (t v : ℝ) :
    markedLimitCov M t φ v ψ =
      testCov (fun k => ∫ x, k x ∂M.prior)
        (projectedMarkedResponse M φ 0 t) (projectedMarkedResponse M ψ 0 v) +
      ∫ s in Ioo 0 (min t v), testCov (fluidLiveMean M s)
        (projectedMarkedResponse M φ s t) (projectedMarkedResponse M ψ s v) := by
  let H := max t v
  have ht : t ≤ H := le_max_left _ _
  have hv : v ≤ H := le_max_right _ _
  refine Eq.trans ?_ (reduce M ht hv (E M φ t) (E M ψ v)
    (fun s => projectedMarkedResponse M φ s t) (fun s => projectedMarkedResponse M ψ s v)
    (E_eq M φ t) (E_eq M ψ v))
  unfold markedLimitCov
  apply gram_project M hφ H t (E_bb M hψ v)
  intro u hu f hf
  rw [EvidenceGram.symm]
  apply gram_project M hψ H v (fixed_bb M u hf)
  intro w hw g _
  rw [EvidenceGram.symm]
  exact (reduce M (hu.trans ht) (hw.trans hv) (K M u f) (K M w g)
    (fun s => backward M s u f) (fun s => backward M s w g)
    (K_eq M u f) (K_eq M w g)).symm

theorem limitCov_evidence_projected (M : Model d) (F : Tests M m n) (t v : ℝ) :
    limitCov M F t .evidence v .evidence =
      testCov (fun k => ∫ x, k x ∂M.prior)
        (projectedEvidenceResponse M 0 t) (projectedEvidenceResponse M 0 v) +
      ∫ s in Ioo 0 (min t v), testCov (fluidLiveMean M s)
        (projectedEvidenceResponse M s t) (projectedEvidenceResponse M s v) :=
  markedLimitCov_projected M (likelihood M) (likelihood M) t v

end NestedSampling
