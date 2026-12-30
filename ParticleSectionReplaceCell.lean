module

public import ParticleSectionReplaceLaw
import all ParticleSectionFlat

/-! # Deterministic estimates for changing a terminal cut

The two cut families satisfy the same integrated continuity and historical
mesh bounds. Only the half difference at the deterministic mesh point
needs a probabilistic comparison.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open Real (exp sqrt log)
namespace ParticleReview.Growing
open Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {π : Measure X} [IsProbabilityMeasure π] {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f g : X → ℝ} {a b H B : ℝ} {n j : ℕ}

private theorem fluid_half (z : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ 1) (n j : ℕ) :
    fluid π z n j (fun x => (f x - g x) / 2) = (fluid π z n j f - fluid π z n j g) / 2 := by
  have hi : Integrable f π := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hk : Integrable g π := .of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hc)
  unfold fluid inflow
  simp_rw [integral_div, integral_sub hi hk, integral_sub hi.integrableOn hk.integrableOn,
    div_right_comm (_ - _) (2:ℝ), sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

private theorem fluid_l1 (z : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (n j : ℕ) :
    |fluid π z n j f| ≤ population n / radius n j * (∫ x, |f x| ∂π) := by
  have hn : 0 < population n := by unfold population; positivity
  induction j with
  | zero =>
    simp only [fluid,Finset.range_zero,Finset.sum_empty,add_zero,radius,pow_zero,div_one,
      abs_mul,abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hn.le
  | succ j ih =>
    rw [fluid_succ,density_step]
    refine (abs_add_le ..).trans (add_le_add ih ?_)
    rw [inflow,abs_div,abs_of_pos (radius_pos n j)]
    have hi : Integrable f π := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
    exact div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans
      (setIntegral_le_integral hi.abs (ae_of_all _ fun x => abs_nonneg _))) (radius_pos n j).le

private theorem envelope_le (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw)
    (hg : ∀ x, |g x| ≤ stripEnvelope D Q z (min a b) (max a b) x) :
    (∫ x, |g x| ∂π) ≤ 2 * |a-b| := by
  obtain ⟨hm,hn,hb⟩ := stripEnvelope_unit D Q hz (min a b) (max a b)
  have hi : Integrable (stripEnvelope D Q z (min a b) (max a b)) π :=
    .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ stripEnvelope D Q z (min a b)
        (max a b) x from hn x)]; exact hb x)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi (ae_of_all _ hg)).trans
    ((stripEnvelope_integral h hz hu (show min a b ≤ max a b from min_le_max)).trans_eq ?_)
  rcases le_total a b with hab|hab
  · rw [min_eq_left hab,max_eq_right hab,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab)]
  rw [min_eq_right hab,max_eq_left hab,abs_of_nonneg (sub_nonneg.mpr hab)]

/-- A family indexed by cut, with historical change controlled by one mesh cell. -/
structure ReplaceFamily (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z : X → ℝ) (u : ℝ → X → ℝ) : Prop where
  measurable : ∀ a, Measurable (u a)
  unit : ∀ a x, |u a x| ≤ 1
  cost : ∀ a b, (∫ x, |(u a x - u b x) / 2| ∂π) ≤ 2 * |a-b|
  mesh : ∀ {n j : ℕ} {t : Slice.Past X n j} {B a : ℝ} {i : SectionCell n},
    MeshGood D Q z t B → a ∈ Icc (leftEdge i) (rightEdge i) →
    |recordSum z (u a) t - recordSum z (u (leftEdge i)) t| ≤ 4 * B

theorem replace_families (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    ReplaceFamily π D Q z (fun a => maskedStep D Q z a f) ∧
    ReplaceFamily π D Q z (fun a x => if z x < a then f x else 0) := by
  have dom (a b : ℝ) := stripEnvelope_dominates D Q hz hf hb
    (show a ∈ Icc (min a b) (max a b) from ⟨min_le_left _ _,le_max_left _ _⟩)
    (show b ∈ Icc (min a b) (max a b) from ⟨min_le_right _ _,le_max_right _ _⟩)
  refine ⟨⟨fun a => measurable_maskedStep D Q hz a hf, fun a => abs_maskedStep D Q hz a hb,
      fun a b => envelope_le h hz hu (fun x => (dom a b x).1),
      fun hm ha => hm.round hz hf hb ha⟩,
    ⟨fun _ => Measurable.ite (measurableSet_lt hz measurable_const) hf measurable_const,
      fun a x => by split <;> simp [hb], fun a b => envelope_le h hz hu (fun x => (dom a b x).2),
      ?_⟩⟩
  intro n j t B a i hm ha
  have ht (x) : |(if z x < a then f x else 0) - (if z x < leftEdge i then f x else 0)| ≤
      4 * sectionCellWeight D Q z i x := by
    have h1 := maskedStep_cell D Q hz (f := fun _ => 1) measurable_const (by simp) ha x
    simp only [maskedStep,sectionStep_one] at h1
    split_ifs at h1 ⊢ <;> simp_all only [sub_self,abs_zero,sub_zero,zero_sub,abs_neg,abs_one]
    all_goals exact (hb x).trans h1
  simp only [recordSum,add_sub_add_comm,← Finset.sum_sub_distrib]
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hm.1 i)
    (by norm_num : (0:ℝ) ≤ 4)))
  simp only [recordSum,mul_add,Finset.mul_sum]
  exact add_le_add ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun _ _ => ht _))
    ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun _ _ => ht _))

variable {u : ℝ → X → ℝ}

theorem ReplaceFamily.compare (hu : ReplaceFamily π D Q z u)
    {t : Slice.Past X n j} (hm : MeshGood D Q z t B) {i : SectionCell n}
    (ha : a ∈ Icc (leftEdge i) (rightEdge i)) (hj : (j:ℝ) / population n ≤ H)
    (b : ℝ) :
    let R := fun g => recordSum z g t - fluid π z n j g
    |R (u a) - R (u b)| ≤ 4 * B + 4 * exp H +
      2 * |R (fun x => (u (leftEdge i) x - u b x) / 2)| := by
  intro R
  have hn : 0 < population n := by unfold population; positivity
  have hn' : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hq : |a - leftEdge i| ≤ (1 / population n)^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha.1)]
    exact (sub_le_iff_le_add').mpr ha.2
  have hi := (inv_radius_le_exp n j).trans (Real.exp_le_exp.mpr hj)
  have hr := radius_pos n j
  have he := fluid_l1 (π := π) z (((hu.measurable a).sub
    (hu.measurable (leftEdge i))).div_const 2) (abs_half_sub_le (hu.unit a)
      (hu.unit (leftEdge i))) n j
  simp only [Pi.sub_apply] at he
  rw [fluid_half z (hu.measurable a) (hu.unit a) (hu.measurable _) (hu.unit _),
    abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num),div_le_iff₀ (by norm_num : (0:ℝ) < 2)] at he
  have hc : |fluid π z n j (u a) - fluid π z n j (u (leftEdge i))| ≤ 4 * exp H := by
    refine he.trans ?_
    rw [div_eq_mul_inv]
    calc
      _ ≤ population n * exp H * (2 * (1 / population n)^2) * 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hi hn.le)
          ((hu.cost _ _).trans (mul_le_mul_of_nonneg_left hq zero_le_two))
          (integral_nonneg fun _ => abs_nonneg _) (by positivity)) zero_le_two
      _ ≤ _ := by field_simp; linarith
  have hh : R (fun x => (u (leftEdge i) x - u b x) / 2) =
      (R (u (leftEdge i)) - R (u b)) / 2 := by
    unfold R
    rw [fluid_half z (hu.measurable _) (hu.unit _) (hu.measurable _) (hu.unit _)]
    simp only [recordSum,← Finset.sum_div,Finset.sum_sub_distrib]
    ring
  rw [hh,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (abs_sub_le _ (R (u (leftEdge i))) _).trans (add_le_add ?_ le_rfl)
  unfold R
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (hu.mesh hm ha) hc)

end ParticleReview.Growing
