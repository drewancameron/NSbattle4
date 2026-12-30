module

public import ParticleMixLift

/-! # A uniform coupling bound for one complete birth

Use the same parent label and the same split blocks for any two
weights. If none of the coins lies in the half-open interval between
the two thresholds, the entire walk agrees from every common starting
state and cut. The probability that some branch differs is explicit.
The destination may still agree after different branches. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview
variable {d n : ℕ} (M : Model d)

namespace Mix
variable (p q : Weight)

/-- The lower endpoint can change a branch, the upper endpoint cannot. -/
def coinDiff : Set (Point d × ℝ) :=
  (fun w => (split M w).1) ⁻¹' (Iio (max (p:ℝ) (q:ℝ)) \ Iio (min (p:ℝ) (q:ℝ)))

theorem measurableSet_coinDiff : MeasurableSet (coinDiff M p q) :=
  (measurableSet_Iio.diff measurableSet_Iio).preimage (measurable_split M).fst

theorem coinDiff_iff (w : Point d × ℝ) : w ∈ coinDiff M p q ↔
    ¬ ((split M w).1 < (p:ℝ) ↔ (split M w).1 < (q:ℝ)) := by
  simp only [coinDiff, mem_preimage, mem_sdiff, mem_Iio, lt_max_iff, lt_min_iff]
  tauto

theorem coinDiff_prob :
    (M.toSamplerData.proposal.prod unitDraw).real (coinDiff M p q) = |(p:ℝ) - (q:ℝ)| := by
  have hm : MeasurePreserving (fun w => (split M w).1)
      (M.toSamplerData.proposal.prod unitDraw) unitDraw :=
    measurePreserving_fst.comp (split_law M)
  have h (r : Weight) : unitDraw.real (Iio (r:ℝ)) = r :=
    by rw [measureReal_def, coin_true, ENNReal.toReal_ofReal r.2.1]
  rw [coinDiff, measureReal_def, hm.measure_preimage
    (measurableSet_Iio.diff measurableSet_Iio).nullMeasurableSet, ← measureReal_def,
    measureReal_sdiff (Iio_subset_Iio min_le_max) measurableSet_Iio,
    show max (p:ℝ) (q:ℝ) = (max p q : Weight).val from rfl,
    show min (p:ℝ) (q:ℝ) = (min p q : Weight).val from rfl, h, h]
  change max (p:ℝ) (q:ℝ) - min (p:ℝ) (q:ℝ) = _
  rcases le_total (p:ℝ) (q:ℝ) with hp | hp
  · rw [max_eq_right hp, min_eq_left hp, abs_of_nonpos (sub_nonpos.mpr hp), neg_sub]
  · rw [max_eq_left hp, min_eq_right hp, abs_of_nonneg (sub_nonneg.mpr hp)]

theorem coinDiff_mono {r s : Weight} (hr : r ∈ Icc (min p q) (max p q))
    (hs : s ∈ Icc (min p q) (max p q)) :
    coinDiff M r s ⊆ coinDiff M p q := by
  have h₁ : min (p:ℝ) (q:ℝ) ≤ min (r:ℝ) (s:ℝ) := le_min hr.1 hs.1
  have h₂ : max (r:ℝ) (s:ℝ) ≤ max (p:ℝ) (q:ℝ) := max_le hr.2 hs.2
  exact fun _ hw => ⟨lt_of_lt_of_le hw.1 h₂,fun h => hw.2 (lt_of_lt_of_le h h₁)⟩

theorem draw_eq_outside {Y : Type*} (g : Bool → Point d × ℝ → Y)
    {w : Point d × ℝ} (hw : w ∉ coinDiff M p q) :
    draw M p g w = draw M q g w := by
  rw [coinDiff_iff, not_not] at hw
  simp only [draw, hw]

/-- The full event block agrees in all its branch decisions. -/
def sameCoins (n : ℕ) : Set (EventNoise M.toSamplerData n) :=
  {e | ∀ j, e.2.2 j ∉ coinDiff M p q}

theorem measurableSet_sameCoins (n : ℕ) : MeasurableSet (sameCoins M p q n) := by
  rw [sameCoins, ofPred_forall]
  exact MeasurableSet.iInter fun _ =>
    (measurableSet_coinDiff M p q).compl.preimage measurable_snd.snd.eval

theorem sameCoins_prob (n : ℕ) :
    (eventLaw M.toSamplerData n).real (sameCoins M p q n) = (1 - |(p:ℝ)-(q:ℝ)|)^M.T := by
  have he : sameCoins M p q n =
      univ ×ˢ univ ×ˢ (univ.pi fun _ : Fin M.toSamplerData.T => (coinDiff M p q)ᶜ) := by
    ext e
    simp [sameCoins, mem_pi]
  rw [he, measureReal_def, eventLaw, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, one_mul, one_mul, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow]
  exact congrArg (· ^ M.T) ((probReal_compl_eq_one_sub
    (μ := M.toSamplerData.proposal.prod unitDraw) (measurableSet_coinDiff M p q)).trans
      (congrArg (1 - ·) (coinDiff_prob M p q)))

theorem someCoinDiff_prob (n : ℕ) :
    (eventLaw M.toSamplerData n).real (sameCoins M p q n)ᶜ = 1 - (1 - |(p:ℝ)-(q:ℝ)|)^M.T := by
  rw [probReal_compl_eq_one_sub (measurableSet_sameCoins M p q n), sameCoins_prob]

theorem someCoinDiff_le :
    1 - (1 - |(p:ℝ)-(q:ℝ)|)^M.T ≤ M.T * |(p:ℝ)-(q:ℝ)| := by
  have he : |(p:ℝ)-(q:ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [p.2.1,p.2.2,q.2.1,q.2.2]
  have h := one_add_mul_le_pow (a := -|(p:ℝ)-(q:ℝ)|) (by linarith) M.T
  rw [← sub_eq_add_neg] at h
  linarith

end Mix

namespace Menu.Lift
open Mix
variable {M} {E : Type*} [MeasurableSpace E] {π : Measure E} {z : E → ℝ}
    {K : Bool → Fin M.T → Kernel E E} (D : Lift M π z K) (p q : Weight)

/-- A single good block works simultaneously for every seed and strict cut. -/
theorem mixed_walk_eq {e : Fin M.T → Point d × ℝ} (h : ∀ j, e j ∉ coinDiff M p q)
    (a : ℝ) (y : E) :
    (D.mixed.presentation p).walk a y e = (D.mixed.presentation q).walk a y e := by
  have hd (j : Fin M.T) (x : E) :
      (D.mixed.presentation p).draw j x (e j) = (D.mixed.presentation q).draw j x (e j) :=
    draw_eq_outside M p q (fun b => (D.presentation b).draw j x) (h j)
  have hs : (fun x j => (D.mixed.presentation p).step j a x (e j)) =
      (fun x j => (D.mixed.presentation q).step j a x (e j)) := by
    funext x j
    simp only [Conull.Presentation.step, Conull.Presentation.likelihood, D.mixed.rank_eq, hd]
  rw [Conull.Presentation.walk, Conull.Presentation.walk, hs]

theorem mixed_birth_eq {e : EventNoise M.toSamplerData n} (h : e ∈ sameCoins M p q n)
    (X : Label n → E) (v : Label n) :
    (D.mixed.presentation p).eventBirth X e v = (D.mixed.presentation q).eventBirth X e v :=
  D.mixed_walk_eq p q h _ _

/-- On one event, the birth is constant over the whole weight interval
for every common cloud and victim. The complement has a measurable cover
even if the union over states and weights need not be measurable. -/
theorem mixed_birth_interval (n : ℕ) :
    (eventLaw M.toSamplerData n).real {e | ∃ r ∈ Icc (min p q) (max p q),
      ∃ s ∈ Icc (min p q) (max p q), ∃ X : Label n → E, ∃ v,
      (D.mixed.presentation r).eventBirth X e v ≠ (D.mixed.presentation s).eventBirth X e v} ≤
      1 - (1 - |(p:ℝ)-(q:ℝ)|)^M.T := by
  rw [← someCoinDiff_prob M p q n]
  refine measureReal_mono ?_
  rintro e ⟨r,hr,s,hs,X,v,hne⟩ he
  have h : e ∈ sameCoins M r s n := fun j hj => he j (coinDiff_mono M p q hr hs hj)
  exact hne (D.mixed_birth_eq r s h X v)

/-- The exceptional block works uniformly over clouds and victim labels.
The left side is outer probability, with no countability condition on E. -/
theorem mixed_birth_disagreement (n : ℕ) :
    (eventLaw M.toSamplerData n).real {e | ∃ X : Label n → E, ∃ v,
      (D.mixed.presentation p).eventBirth X e v ≠ (D.mixed.presentation q).eventBirth X e v} ≤
      1 - (1 - |(p:ℝ)-(q:ℝ)|)^M.T := by
  refine (measureReal_mono ?_).trans (D.mixed_birth_interval p q n)
  intro e he
  exact ⟨p,⟨min_le_left _ _,le_max_left _ _⟩,q,⟨min_le_right _ _,le_max_right _ _⟩,he⟩

theorem mixed_birth_disagreement_le (n : ℕ) :
    (eventLaw M.toSamplerData n).real {e | ∃ X : Label n → E, ∃ v,
      (D.mixed.presentation p).eventBirth X e v ≠ (D.mixed.presentation q).eventBirth X e v} ≤
      M.T * |(p:ℝ)-(q:ℝ)| :=
  (D.mixed_birth_disagreement p q n).trans (someCoinDiff_le M p q)

end Menu.Lift
end ParticleReview
