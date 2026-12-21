module

public import RefreshCenteredDrift
public import EvidenceCovarianceRegular

/-! # Adaptive prediction at a perturbed mass

At a given realized cloud both competing schedules are held fixed. The
constant-density part of the historical record cancels identically.
The only fluid error has quadratic size in the displacement of the cut.
There is no empirical process or population limit in this statement. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling EvidenceBounds Set
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S R : RefreshSchedule M)
  {f : Point d → ℝ} {q C : ℝ}

def adaptiveDifference (q : ℝ) (f : Point d → ℝ) (x : Point d) :=
  refreshProduct M S.moves q f x - refreshProduct M R.moves q f x

theorem adaptiveDifference_bb (q : ℝ) (hf : BB f) : BB (adaptiveDifference S R q f) := by
  have h (Q : RefreshSchedule M) : BB (refreshProduct M Q.moves q f) :=
    ⟨measurable_refreshProduct M Q.moves Q.markov_moves q hf.meas,_,
      abs_refreshProduct_le M Q.moves Q.markov_moves q hf.bound.choose_spec⟩
  exact (h S).sub (h R)

theorem adaptiveDifference_zero (hS : S.Reversible) (hR : R.Reversible)
    (q : ℝ) (hf : BB f) :
    (∫ x, cutTest M q (adaptiveDifference S R q f) x ∂M.prior) = 0 := by
  let A := {x | M.mass x < q}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have hi (Q : RefreshSchedule M) : IntegrableOn (refreshProduct M Q.moves q f) A M.prior :=
    Integrable.of_bound (measurable_refreshProduct M Q.moves Q.markov_moves q hf.meas).aestronglyMeasurable
      _ (ae_of_all _ (abs_refreshProduct_le M Q.moves Q.markov_moves q hf.bound.choose_spec))
  have he (Q : RefreshSchedule M) (hQ : Q.Reversible) :=
    setIntegral_refreshProduct M Q.moves Q.markov_moves (Q.reversible_moves hQ) q
      hf.meas hf.bound.choose_spec
  change (∫ x, A.indicator (adaptiveDifference S R q f) x ∂M.prior) = 0
  rw [integral_indicator hA]
  unfold adaptiveDifference A
  rw [integral_sub (hi S) (hi R),he S hS,he R hR,sub_self]

theorem adaptiveDifference_strip (hS : S.Reversible) (hR : R.Reversible)
    (s q : ℝ) (hf : BB f) :
    fluidRecordMean M s (cutTest M q (adaptiveDifference S R q f)) =
      ∫ x, cutoffErrorDensity M s q x * adaptiveDifference S R q f x ∂M.prior := by
  obtain ⟨hm,_,hb⟩ := adaptiveDifference_bb S R q hf
  rw [fluidRecordMean_cutTest_exact M s q hm hb,adaptiveDifference_zero S R hS hR q hf,
    mul_zero,zero_add]

theorem adaptiveDifference_exact (hS : S.Reversible) (hR : R.Reversible)
    {s : ℝ} (hq : q ≤ r s) (hf : BB f) :
    fluidRecordMean M s (cutTest M q (adaptiveDifference S R q f)) = 0 := by
  rw [adaptiveDifference_strip S R hS hR s q hf,cutoffErrorDensity_eq_zero M hq]
  simp

theorem adaptiveDifference_quadratic (hS : S.Reversible) (hR : R.Reversible)
    (s : ℝ) (hq : q ≤ 1) (hf : BB f)
    (hb : ∀ x, |adaptiveDifference S R q f x| ≤ C) :
    |fluidRecordMean M s (cutTest M q (adaptiveDifference S R q f))| ≤
      (q-r s)^2 / (2*(r s)^2) * C := by
  rw [adaptiveDifference_strip S R hS hR s q hf,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le ((integrable_cutoffErrorDensity M s q).abs.mul_const C)
    (ae_of_all _ fun x => ?_)).trans
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (integral_abs_cutoffErrorDensity_le M s hq)
      ((abs_nonneg _).trans (hb 0))
  · rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

end ParticleReview
