module

public import ParticleMixFallback
import EvidenceLikelihoodVariance
import Mathlib.Probability.Moments.Variance

/-! # Zero covariance trace on nested strict cuts

When the fluid trace vanishes, both coordinates agree almost everywhere
with constants on that strict cut. The same constants work on all later
cuts. On a cloud with the first coordinate constant, the unregularized
weight is exactly one half, independently of the next deletion order. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {x y z : E → ℝ} {ι : Type} {K : ι → Fin M.T → Kernel E E}

namespace Menu.Lift
variable (D : Lift M π z K) {s : ℝ}

private theorem feature_trimmed_memLp (bx : MemLp x 2 π) (s : ℝ) :
    MemLp (x ∘ D.encode) 2 (trimmedLaw M s) := by
  have he : MeasurePreserving D.encode M.prior π := ⟨D.measurable_encode,D.map_prior⟩
  exact ((bx.comp_measurePreserving he).restrict _).smul_measure ENNReal.ofReal_ne_top

variable [Nonempty ι]

private theorem feature_spread_eq (hx : Measurable x) (bx : MemLp x 2 π) (hs : 0 ≤ s) :
    spreadAt π z x s = variance (x ∘ D.encode) (trimmedLaw M s) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hz : Measurable z := D.rank_eq i ▸ (D.presentation i).measurable_rank
  let := trimmedLaw_probability M hs
  rw [variance_eq_sub (D.feature_trimmed_memLp bx s),spreadAt,
    ← D.fluidLiveMean_eq_cutMean hz (f := fun u => x u ^ 2) (hx.pow_const 2),
    ← D.fluidLiveMean_eq_cutMean hz hx,integral_trimmedLaw,integral_trimmedLaw]
  rfl

private theorem ae_trimmed_iff (M : Model d) (s : ℝ) {p : Point d → Prop} :
    (∀ᵐ v ∂trimmedLaw M s, p v) ↔ ∀ᵐ v ∂M.prior, M.mass v < r s → p v := by
  have hr : 0 < r s := Real.exp_pos _
  rw [trimmedLaw,Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr)).ne',
    ae_restrict_iff' (measurableSet_lt M.measurable_mass measurable_const)]
  rfl

/-- This is an almost-everywhere assertion under the original prior.
It imposes no condition on seeds at the boundary of the cut. -/
theorem flat_features (hx : Measurable x) (hy : Measurable y)
    (bx : MemLp x 2 π) (by' : MemLp y 2 π)
    (hs : 0 ≤ s) (ht : spreadAt π z x s + spreadAt π z y s = 0) :
    ∃ a b : ℝ, ∀ᵐ v ∂M.prior, M.mass v < r s → x (D.encode v) = a ∧ y (D.encode v) = b := by
  let := trimmedLaw_probability M hs
  rw [D.feature_spread_eq hx bx hs,D.feature_spread_eq hy by' hs] at ht
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (variance_nonneg _ _) (variance_nonneg _ _)).mp ht
  have ha := ae_eq_integral_of_variance_eq_zero (D.feature_trimmed_memLp bx s) h₁
  have hb := ae_eq_integral_of_variance_eq_zero (D.feature_trimmed_memLp by' s) h₂
  exact ⟨_,_,(ae_trimmed_iff M s).mp (ha.and hb)⟩

include D in
/-- Zero trace persists because all later strict cuts are nested inside
the first. No continuity or nondegeneracy of either feature is needed. -/
theorem flat_later (hx : Measurable x) (hy : Measurable y)
    (bx : MemLp x 2 π) (by' : MemLp y 2 π)
    (hs : 0 ≤ s) (ht : spreadAt π z x s + spreadAt π z y s = 0)
    {t : ℝ} (hst : s ≤ t) : spreadAt π z x t + spreadAt π z y t = 0 := by
  obtain ⟨a,b,ha⟩ := D.flat_features hx hy bx by' hs ht
  have h : ∀ᵐ v ∂trimmedLaw M t, x (D.encode v) = a ∧ y (D.encode v) = b := by
    apply (ae_trimmed_iff M t).mpr
    filter_upwards [ha] with v hv he
    exact hv (he.trans_le (Real.exp_le_exp.mpr (neg_le_neg hst)))
  let := trimmedLaw_probability M (hs.trans hst)
  have hv {u : Point d → ℝ} {c : ℝ} (hu : ∀ᵐ v ∂trimmedLaw M t, u v = c) :
      variance u (trimmedLaw M t) = 0 := by
    rw [variance_congr (Y := fun _ => c) hu,← covariance_self measurable_const.aemeasurable,
      covariance_const_left]
  rw [D.feature_spread_eq hx bx (hs.trans hst),D.feature_spread_eq hy by' (hs.trans hst),
    hv (u := x ∘ D.encode) (c := a) (h.mono fun _ he => he.1),
    hv (u := y ∘ D.encode) (c := b) (h.mono fun _ he => he.2),add_zero]

end Menu.Lift

namespace Mix.Covariance
open Menu

/-- The cloud can include ties. Constancy of just the first feature
already forces the equal mixture after any deletion. -/
theorem raw_fit_constant (hz : Measurable z) (hx : Measurable x) (hy : Measurable y)
    (n k : ℕ) (X : Label n → E) (o : OrderCode n) {a : ℝ} (hc : ∀ j, x (X j) = a) :
    ((borelFit z hz (features x y) (measurable_features hx hy) raw measurable_raw).c
      n k X o : ℝ) = 1/2 := by
  have h : physicalCov z x y X o = 0 :=
    (weight_half_iff zero_lt_one (fun i => physicalMean z (features x y i) X o)).mp
      (fit_constant hz hx hy zero_lt_one n k X o (fun _ => hc _))
  rw [raw_fit hz hx hy,h,zero_div,add_zero]

end Mix.Covariance
end ParticleReview
