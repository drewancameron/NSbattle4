module

public import ParticleConullStop
public import ParticleShrinkingSqueeze

/-! # Pathwise bounds for shrinking target payoff stops

The argument uses the dominance of the deleted sum by the total deleted
width times the current live mean. It can therefore be applied on a
single full-measure event for all tolerances at once.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Conull.Payoff
open Presentation (TargetNoise)
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] {P : Presentation S E} (g : Payoff P) {δ ε H : ℝ}

theorem liveMean_mem (hb : ∀ y, g.value y ≤ 1) (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) :
    P.targetLiveMean n ζ k g.value ∈ Set.Ioc (0:ℝ) 1 := by
  have hn : 0 < population n := by unfold population; positivity
  rw [Presentation.targetLiveMean]
  refine ⟨div_pos (Finset.sum_pos (fun _ _ => g.pos _) Finset.univ_nonempty) hn,
    (div_le_iff₀ hn).mpr ?_⟩
  calc
    _ ≤ ∑ _ : Label n, (1:ℝ) := Finset.sum_le_sum fun _ _ => hb _
    _ = _ := by simp [Label,population]

theorem weight_lt (hb : ∀ y, g.value y ≤ 1) (hδ : 0 < δ) (n : ℕ) (ζ : TargetNoise M E n)
    (hdead : ∀ k, g.dead n ζ k ≤ (1 - remainingWeight n k) * P.targetLiveMean n ζ k g.value) :
    remainingWeight n (g.index δ n ζ) < δ / (1 + δ) := by
  let k := g.index δ n ζ
  have h := (g.index_first_all hδ n ζ).1.2.trans_le (mul_le_mul_of_nonneg_left (hdead k) hδ.le)
  rw [live, ← mul_assoc, mul_lt_mul_iff_left₀ (g.liveMean_mem hb n ζ k).1] at h
  apply (lt_div_iff₀ (by positivity : 0 < 1 + δ)).mpr
  linarith

theorem weight_le (hb : ∀ y, g.value y ≤ 1) (hδ : 0 < δ) (n : ℕ) (ζ : TargetNoise M E n)
    (hdead : ∀ k, g.dead n ζ k ≤ (1 - remainingWeight n k) * P.targetLiveMean n ζ k g.value) :
    remainingWeight n (g.index δ n ζ) ≤ δ :=
  (g.weight_lt hb hδ n ζ hdead).le.trans (div_le_self hδ.le (by linarith))

theorem completed_lt_index (hb : ∀ y, g.value y ≤ 1) (hδ : 0 < δ) (n : ℕ)
    (ζ : TargetNoise M E n)
    (hdead : ∀ k, g.dead n ζ k ≤ (1 - remainingWeight n k) * P.targetLiveMean n ζ k g.value)
    (hH : 0 ≤ H) (hd : δ < r H) :
    completed n H < g.index δ n ζ := by
  by_contra! h
  have hw : remainingWeight n (completed n H) ≤ remainingWeight n (g.index δ n ζ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr h)) (by positivity))
  exact hd.not_ge ((sub_nonneg.mp (remainingWeight_sub_r_bounds n hH).1).trans
    (hw.trans (g.weight_le hb hδ n ζ hdead)))

/-- At a hit on event one, the previous sum is empty. At later hits,
minimality gives the failed strict comparison on the preceding event. -/
theorem prior_le (hb : ∀ y, g.value y ≤ 1) (hδ : 0 < δ) (n : ℕ) (ζ : TargetNoise M E n) :
    δ * g.dead n ζ (g.index δ n ζ - 1) ≤ remainingWeight n (g.index δ n ζ - 1) := by
  let j := g.index δ n ζ - 1
  have hw : 0 ≤ remainingWeight n j := (Real.exp_pos _).le
  change δ * g.dead n ζ j ≤ remainingWeight n j
  by_cases hj : j = 0
  · rw [hj,dead,Finset.range_zero,Finset.sum_empty,mul_zero]
    exact (Real.exp_pos _).le
  have he : δ * g.dead n ζ j ≤ g.live n ζ j := by
    by_contra! hlt
    exact (g.index_first_all hδ n ζ).2 j (by unfold j at *; omega)
      ⟨Nat.one_le_iff_ne_zero.mpr hj,hlt⟩
  exact he.trans (mul_le_of_le_one_right hw (g.liveMean_mem hb n ζ j).2)

theorem ratio_bounds (hb : ∀ y, g.value y ≤ 1) (hδ : 0 < δ) (n : ℕ) (ζ : TargetNoise M E n) :
    remainingWeight n 1 * g.dead n ζ (g.index δ n ζ - 1) ≤
      remainingWeight n (g.index δ n ζ) / δ ∧
    remainingWeight n (g.index δ n ζ) / δ <
      g.dead n ζ (g.index δ n ζ) / P.targetLiveMean n ζ (g.index δ n ζ) g.value := by
  have hk := (g.index_first_all hδ n ζ).1.1
  constructor
  · apply (le_div_iff₀ hδ).mpr
    rw [mul_assoc,mul_comm _ δ]
    exact (mul_le_mul_of_nonneg_left (g.prior_le hb hδ n ζ)
      (show 0 ≤ remainingWeight n 1 from (Real.exp_pos _).le)).trans_eq
        (Shrinking.weight_pred n _ hk)
  · rw [div_lt_div_iff₀ hδ (g.liveMean_mem hb n ζ _).1, mul_comm _ δ]
    exact (g.index_first_all hδ n ζ).1.2

theorem ratio_close (hb : ∀ y, g.value y ≤ 1) (hδ : 0 < δ) (hε : 0 < ε) (hd : δ < ε)
    (n : ℕ) (ζ : TargetNoise M E n)
    (hdead : ∀ k, g.dead n ζ k ≤ (1 - remainingWeight n k) * P.targetLiveMean n ζ k g.value)
    (hq : 1 - ε < remainingWeight n 1)
    (ht : ∀ j, |g.dead n ζ j + g.live n ζ j - ∫ x, g.value x ∂P.prior| < ε)
    (hl : 1 - ε < P.targetLiveMean n ζ (g.index δ n ζ) g.value) :
    |remainingWeight n (g.index δ n ζ) / δ - ∫ x, g.value x ∂P.prior| < 3 * ε := by
  let k := g.index δ n ζ
  have hk : 1 ≤ k := (g.index_first_all hδ n ζ).1.1
  have hi : Integrable g.value P.prior := Integrable.of_bound g.measurable.aestronglyMeasurable
    1 (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (g.pos y).le]; exact hb y)
  have hZ : (∫ x, g.value x ∂P.prior) ≤ 1 :=
    (integral_mono hi (integrable_const (1:ℝ)) hb).trans_eq (by simp)
  have hw := g.weight_le hb hδ n ζ hdead
  have hw0 : 0 < remainingWeight n k := Real.exp_pos _
  have hq0 : 0 ≤ remainingWeight n 1 := (Real.exp_pos _).le
  have hq1 : remainingWeight n 1 ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
  obtain ⟨h1,h2⟩ := g.ratio_bounds hb hδ n ζ
  refine Shrinking.ratio_squeeze hZ hε hq0 hq1 hq (hw.trans_lt hd) (div_pos hw0 hδ).le
    ((div_le_one hδ).mpr hw) hl (ht (k-1)) (ht k) ?_ ?_
  · rw [live,mul_add, ← mul_assoc, Shrinking.weight_pred n k hk]
    exact sub_le_iff_le_add.mpr (add_le_add h1
      (mul_le_of_le_one_right hw0.le (g.liveMean_mem hb n ζ (k-1)).2))
  · have hpos := (g.liveMean_mem hb n ζ k).1
    exact ((lt_div_iff₀ hpos).mp h2).le.trans (le_add_of_nonneg_right (mul_pos hw0 hpos).le)

end ParticleReview.Conull.Payoff
