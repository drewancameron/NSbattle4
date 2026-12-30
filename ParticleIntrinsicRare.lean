module

public import ParticleIntrinsicReentry
public import ParticleIntrinsicTail

/-! # Arbitrarily small reentry on positive-probability initial clouds

Place each label beyond the same radial threshold on the negative ray.
The rectangle has explicit product probability under IID initialization.
The reentry bound holds before the deletion order is drawn.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Intrinsic
open Menu

def darkCloud (b : ℝ) (n : ℕ) : Set (Label n → ℝ × ℝ) :=
  {X | ∀ i, b < (X i).1 ∧ (X i).2 = -1}

theorem measurableSet_darkCloud (b : ℝ) (n : ℕ) : MeasurableSet (darkCloud b n) := by
  unfold darkCloud
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have hi : Measurable (fun X : Label n → ℝ × ℝ => X i) := measurable_pi_apply i
  exact hi ((measurableSet_Ioi (a := b)).prod (measurableSet_singleton (-1:ℝ)))

theorem darkCloud_mass {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (Measure.pi fun _ : Label n => prior coin).real (darkCloud b n) =
      (1 / (2 * (1 + b)))^(n+2) := by
  let S := Ioi b ×ˢ ({-1} : Set ℝ)
  have he : darkCloud b n = univ.pi (fun _ : Label n => S) := by
    ext X
    simp [darkCloud,mem_pi,S]
  have hrad : radial.real (Ioi b) = 1 / (1+b) := by
    rw [radial,map_measureReal_apply measurable_subtype_coe measurableSet_Ioi]
    exact RankPresentation.HeavyTail.prior_tail hb
  have hs : (prior coin).real S = 1 / (2 * (1+b)) := by
    rw [prior,measureReal_prod_prod,hrad,coin_minus]
    field_simp
  rw [he,measureReal_def,Measure.pi_pi,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,ENNReal.toReal_pow]
  exact congrArg (· ^ (n+2)) hs

variable {m n : ℕ} {hm : 0 < m} (R : Run coin down hm)

/-- A single order-independent event gives the bound even when the
initial cloud has tied ranks. -/
theorem darkCloud_reentry {b : ℝ} (hb : 0 ≤ b) {X : Label n → ℝ × ℝ}
    (hx : X ∈ darkCloud b n) (o : OrderCode n) :
    0 < fittedBirth R 0 X o {1} ∧ fittedBirth R 0 X o {1} ≤ m / (2 * (1 + b:ℝ)) := by
  have hmiss (i : Label n) : (X i).2 ≠ 1 := by rw [(hx i).2]; norm_num
  obtain ⟨he,hp⟩ := bright_reentry R 0 X o (fun _ => hmiss _)
  let a := down (X (victimRank down X o))
  let p := physicalMean down down X o
  have hfit : p ≤ 1 := by
    unfold p
    rw [← fit_eq measurable_down (increasing coin).range 0 X o]
    exact ((increasing coin).fitted.c n 0 X o).2.2
  have ha : p * a ≤ 1 / (1+b) := by
    refine (mul_le_of_le_one_left (down_mem _).1.le hfit).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_right
      ((hx _).1.le.trans (le_max_right _ _)) 1)
  have hs : p * a ≤ 1 := (mul_le_of_le_one_left (down_mem _).1.le hfit).trans (down_mem _).2
  have hpow := one_add_mul_le_pow (show -2 ≤ -(p * a) by linarith) m
  rw [← sub_eq_add_neg] at hpow
  refine ⟨hp,?_⟩
  rw [he]
  change 1/2 * (1 - (1 - p * a)^m) ≤ _
  calc
    _ ≤ 1/2 * (m * (p * a)) := by linarith only [hpow]
    _ ≤ 1/2 * (m * (1 / (1+b))) := by gcongr
    _ = _ := by field_simp

/-- The first physical reentry probability has no positive essential
lower bound under the actual IID initial law, for every fixed row. -/
theorem bright_reentry_rare {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ A : Set (Label n → ℝ × ℝ), MeasurableSet A ∧
      0 < (Measure.pi fun _ : Label n => prior coin).real A ∧
      ∀ X ∈ A, (∀ i, X i ∈ rays ∧ (X i).2 = -1) ∧
        ∀ o : OrderCode n, 0 < fittedBirth R 0 X o {1} ∧ fittedBirth R 0 X o {1} < ε := by
  let b := (m:ℝ) / ε
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨darkCloud b n,measurableSet_darkCloud _ _,?_,fun X hx => ⟨fun i => ?_,fun o => ?_⟩⟩
  · rw [darkCloud_mass hb]
    positivity
  · exact ⟨⟨hb.trans (hx i).1.le,Or.inl (hx i).2⟩,(hx i).2⟩
  obtain ⟨hp,hu⟩ := darkCloud_reentry R hb hx o
  refine ⟨hp,hu.trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)⟩
  rw [show ε * (2 * (1+b)) = 2 * ε + 2 * m by unfold b; field_simp]
  linarith [Nat.cast_nonneg (α := ℝ) m]

end ParticleReview.Intrinsic
