module

public import ParticleBandLaw

/-! # Moving targets with negligible entrance budget in the cutoff band

When the outer and inner entrance budgets differ by a vanishing amount,
the budget below the exact fluid rank determines live absence up to a
vanishing absolute error. No limit of that central budget is required. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ} {x : Point d} {A : ℕ → Set (Point d)}

private theorem budget_order (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hw : Tendsto w atTop atTop) (t : ℕ → ℝ) (A : ℕ → Set (Point d)) :
    ∀ᶠ n in atTop,
      let U := fun a => bandBudget M δ n (A n ∩ {y | M.mass y < a})
      let a := r (t n)
      let b := w n * bandWidth n (t n)
      0 ≤ U (a-b) ∧ U (a-b) ≤ U a ∧ U a ≤ U (a+b) := by
  filter_upwards [hd.eventually_le_const zero_lt_one,hw.eventually_ge_atTop 0] with n hn hw'
  intro U a b
  have hl := log_nonneg ((one_le_div (hδ n)).mpr hn)
  have hp : 0 < population n := by unfold population; positivity
  have hb : 0 ≤ b := mul_nonneg hw' (bandWidth_pos ..).le
  have hm : Monotone U := by
    intro u v huv
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (measureReal_mono fun _ hy => ⟨hy.1,lt_of_lt_of_le hy.2 huv⟩) hp.le) hl
  exact ⟨mul_nonneg (mul_nonneg hp.le measureReal_nonneg) hl,
    hm (sub_le_self _ hb),hm (le_add_of_nonneg_right hb)⟩

private theorem exp_budget_gap {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (huv : u ≤ v) :
    exp (-(c*u)) - exp (-(c*v)) ≤ c * (v-u) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(c*(v-u)))) (exp_pos (-(c*u))).le
  rw [← exp_add,show -(c*u) + -(c*(v-u)) = -(c*v) by ring] at h
  have he : exp (-(c*u)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hu))
  have hm := mul_le_of_le_one_left (mul_nonneg hc (sub_nonneg.mpr huv)) he
  linarith only [h,hm]

/-- The exact fluid cut gives the exponential approximation even for
an oscillating or unbounded central entrance budget. -/
theorem gaussian_band_clear (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hw : Tendsto w atTop atTop)
    (hw' : Tendsto (fun n => w n * bandWidth n (t n) / r (t n)) atTop (𝓝 0))
    (hA : ∀ n, MeasurableSet (A n))
    (hgap : Tendsto (fun n =>
      bandBudget M δ n (bandSet M A (fun n => r (t n) + w n * bandWidth n (t n)) n) -
      bandBudget M δ n (bandSet M A (fun n => r (t n) - w n * bandWidth n (t n)) n))
        atTop (𝓝 0)) :
    Tendsto (fun n => bandAbsent M δ n (A n) -
      exp (-(fineRate M x * bandBudget M δ n (bandSet M A (fun n => r (t n)) n))))
        atTop (𝓝 0) := by
  have hg := hgap.const_mul (fineRate M x)
  rw [mul_zero] at hg
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [gaussian_band_miss M hx hδ hd hbig ht hw hw' (half_pos he),
    budget_order M hδ hd hw t A,hg.eventually_lt_const (half_pos he)] with n h horder hsmall
  obtain ⟨hl,hu⟩ := h _ (hA n)
  obtain ⟨hz,hi,ho⟩ := horder
  have hc := (fineRate_pos M x).le
  have h₁ := (exp_budget_gap hc hz hi).trans_lt
    ((mul_le_mul_of_nonneg_left (sub_le_sub ho le_rfl) hc).trans_lt hsmall)
  have h₂ := (exp_budget_gap hc (hz.trans hi) ho).trans_lt
    ((mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hi) hc).trans_lt hsmall)
  rw [Real.dist_eq,sub_zero,abs_lt]
  unfold bandSet
  constructor <;> linarith only [hl,hu,h₁,h₂]

/-- Under the same gap condition, presence is equivalent to divergence
of the entrance budget inside the strict fluid cut. -/
theorem gaussian_band_clear_iff (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hw : Tendsto w atTop atTop)
    (hw' : Tendsto (fun n => w n * bandWidth n (t n) / r (t n)) atTop (𝓝 0))
    (hA : ∀ n, MeasurableSet (A n))
    (hgap : Tendsto (fun n =>
      bandBudget M δ n (bandSet M A (fun n => r (t n) + w n * bandWidth n (t n)) n) -
      bandBudget M δ n (bandSet M A (fun n => r (t n) - w n * bandWidth n (t n)) n))
        atTop (𝓝 0)) :
    ModePresent M δ A ↔ ModeLarge M δ (bandSet M A (fun n => r (t n))) := by
  constructor
  · intro h
    have hu : Tendsto (fun n => bandBudget M δ n
        (bandSet M A (fun n => r (t n) + w n * bandWidth n (t n)) n)) atTop atTop :=
      (band_mode M hδ hd hbig ht hw hw' hA).2 h
    apply tendsto_atTop.2
    intro b
    filter_upwards [budget_order M hδ hd hw t A,hgap.eventually_le_const one_pos,
      hu.eventually_ge_atTop (b+1)] with n horder hg hn
    change b ≤ bandBudget M δ n (bandSet M A (fun n => r (t n)) n)
    unfold bandSet at hg hn ⊢
    linarith only [hg,hn,horder.2.1]
  · intro h
    have hc := gaussian_band_clear M hx hδ hd hbig ht hw hw' hA hgap
    have hh : Tendsto (fun n => bandBudget M δ n (bandSet M A (fun n => r (t n)) n))
        atTop atTop := h
    have hu := hc.add (tendsto_exp_neg_atTop_nhds_zero.comp (hh.const_mul_atTop (fineRate_pos M x)))
    change Tendsto (fun n => bandAbsent M δ n (A n)) atTop (𝓝 0)
    simpa only [Function.comp_apply,sub_add_cancel,add_zero] using hu

end ParticleReview.Shrinking
