module

public import ParticleSectionSurvivors
public import ParticleSectionCenter
import all ParticleSectionFluid

/-! # Live marks from two deterministic strict record tests

A strict rank mask either selects only live labels or includes every
live label. The absolute error of the masked sum is thus bounded by
its count discrepancy, including when the current cut has ties.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Growing
open Pool Menu Location

variable {X Ω : Type} {z f : X → ℝ} {n j : ℕ}

theorem PastOrdered.mask_error {t : Slice.Past X n j} (ho : PastOrdered z t)
    (o : OrderCode n) (hb : ∀ x, |f x| ≤ 1) (a : ℝ) :
    |(∑ i, f (t.2 i)) - recordSum z (fun x => if z x < a then f x else 0) t| ≤
    |recordSum z (fun x => if z x < a then (1:ℝ) else 0) t - population n| := by
  let y (i : Fin j) := (t.1 i).1 (victimRank z (t.1 i).1 (t.1 i).2.1)
  have hN : (∑ _ : Label n, (1:ℝ)) = population n := by simp [population, Label]
  unfold recordSum
  rcases le_or_gt a (cut z t.2 o) with ha | ha
  · have hd (g : X → ℝ) : (∑ i, if z (y i) < a then g (y i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right (not_lt_of_ge (ha.trans (ho o i)))
    rw [hd f, hd (fun _ => 1), add_zero, add_zero, abs_sub_comm _ (population n), ← hN,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (le_abs_self _))
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only
    split <;> simp [hb]
  · have hl (g : X → ℝ) : (∑ i, if z (t.2 i) < a then g (t.2 i) else 0) =
        ∑ i, g (t.2 i) := Finset.sum_congr rfl fun i _ =>
      ite_eq_left ((Slice.le_cut z t.2 o i).trans_lt ha)
    rw [hl f, hl (fun _ => 1), hN, add_sub_cancel_left, sub_add_cancel_left, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (le_abs_self _))
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only
    split <;> simp [hb]

variable [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {F : ℝ → X → Ω → X} {ζ : DirectNoise X Ω n} {R H : ℝ}

omit [IsProbabilityMeasure π] in
theorem PastOrdered.trim (ho : PastOrdered z (Slice.past z F j ζ))
    (hz : Measurable z) (hu : π.map z = unitDraw) (hb : ∀ x, |f x| ≤ 1)
    (hr : |recordSum z (fun x => if z x < radius n j then f x else 0) (Slice.past z F j ζ) -
      fluid π z n j (fun x => if z x < radius n j then f x else 0)| ≤ R)
    (hc : |recordSum z (fun x => if z x < radius n j then (1:ℝ) else 0) (Slice.past z F j ζ) -
      fluid π z n j (fun x => if z x < radius n j then (1:ℝ) else 0)| ≤ R) :
    |History.liveMean f n j (directHistory z F n ζ) - inflow π z n j f| ≤
      2 * R / population n := by
  have hn : 0 < population n := by unfold population; positivity
  rw [fluid_at_radius hz hu n j] at hc
  have h := (ho.mask_error (ζ.2 j).1 hb (radius n j)).trans hc
  rw [fluid_below hz n j f le_rfl, div_mul_eq_mul_div, mul_div_assoc] at hr
  let L := ∑ i, f ((Slice.past z F j ζ).2 i)
  change |L / population n - inflow π z n j f| ≤ _
  rw [div_sub' hn.ne', abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right ((abs_sub_le _ _ _).trans
    ((add_le_add h hr).trans_eq (two_mul R).symm)) hn.le

theorem PastOrdered.weighted_trim (ho : PastOrdered z (Slice.past z F j ζ))
    (hz : Measurable z) (hu : π.map z = unitDraw) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hr : |recordSum z (fun x => if z x < radius n j then f x else 0) (Slice.past z F j ζ) -
      fluid π z n j (fun x => if z x < radius n j then f x else 0)| ≤ R)
    (hc : |recordSum z (fun x => if z x < radius n j then (1:ℝ) else 0) (Slice.past z F j ζ) -
      fluid π z n j (fun x => if z x < radius n j then (1:ℝ) else 0)| ≤ R)
    (hH : 0 ≤ H) (hj : j ≤ NestedSampling.completed n H) :
    |remainingWeight n j * History.liveMean f n j (directHistory z F n ζ) -
      ∫ x in {x | z x < Real.exp (-(j:ℝ) / population n)}, f x ∂π| ≤
        (2 * R + 2 * H) / population n := by
  let a := Real.exp (-(j:ℝ) / population n)
  let L := History.liveMean f n j (directHistory z F n ζ)
  let m := inflow π z n j f
  let I := fun b => ∫ x in {x | z x < b}, f x ∂π
  have ha : 0 < a := Real.exp_pos _
  have hle : a ≤ radius n j := by
    rw [show a = (Real.exp (j / population n))⁻¹ by rw [← Real.exp_neg, ← neg_div]]
    exact (inv_le_comm₀ (Real.exp_pos _) (radius_pos n j)).mpr (inv_radius_le_exp n j)
  have h1 := hle.trans (radius_le_one n j)
  have he : |a * (L - m)| ≤ 2 * R / population n := by
    rw [abs_mul, abs_of_pos ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (ho.trim hz hu hb hr hc)
  have hg : |(radius n j - a) * m| ≤ H / population n := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_inflow_le hz hu hb n j)).trans
      (radius_gap hH hj)
  have hi : |I (radius n j) - I a| ≤ H / population n :=
    (cut_change hz hu ⟨ha.le,h1⟩ ⟨(radius_pos n j).le,radius_le_one n j⟩ hle hf hb).trans
      ((le_abs_self _).trans (radius_gap hH hj))
  have hm : I (radius n j) = radius n j * m := (mul_div_cancel₀ _ (radius_pos n j).ne').symm
  change |a * L - I a| ≤ _
  rw [show a * L - I a = a * (L - m) - (radius n j - a) * m + (I (radius n j) - I a)
    by rw [hm]; ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add he hg)) hi).trans_eq ?_)
  ring

end ParticleReview.Growing
