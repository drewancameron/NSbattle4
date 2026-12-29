module

public import ParticleModerateDriftCoarse
public import Mathlib.Probability.ConditionalProbability

/-! # Reducing exponential negligibility to ordinary second moments

A change of row law with density bounded by exp(L h²) only costs a fixed
factor when passing from moments of order ⌊h²⌋+1 to moments through order
four. In particular one may condition on a putative exceptional event.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling ProbabilityTheory
open scoped ENNReal
namespace ParticleReview.Moderate
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {h : ℕ → ℝ}
  {μ ν : ∀ n, Measure (Ω n)}

def Tilt (μ : ∀ n, Measure (Ω n)) (h : ℕ → ℝ) (ν : ∀ n, Measure (Ω n)) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ (q : ℝ≥0∞), q ≤ 4 →
    ∀ {X : Ω n → ℝ}, MemLp X (order h n) (μ n) →
      MemLp X q (ν n) ∧ lpNorm X q (ν n) ≤ D * lpNorm X (order h n) (μ n)

theorem tilt_of_density (hh : Scale h) [∀ n, IsProbabilityMeasure (ν n)] {L : ℝ} (hL : 0 < L)
    (hν : ∀ n, ν n ≤ ENNReal.ofReal (Real.exp (L * h n ^ 2)) • μ n) :
    Tilt μ h ν := by
  refine ⟨Real.exp L, Real.exp_pos _, ?_⟩
  filter_upwards [hh.speed.eventually (eventually_ge_atTop 4)] with n hn
  intro q hq X hm
  let p := order h n
  have hp : 0 < (p : ℝ) := by exact_mod_cast order_pos h n
  have hqp : q ≤ (p : ℝ≥0∞) := hq.trans (by
    have ht : (4:ℝ) ≤ (p : ℝ) := hn.trans (order_ge h n)
    exact_mod_cast ht)
  let c := ENNReal.ofReal (Real.exp (L * h n ^ 2))
  have ht : MemLp X (p : ℝ≥0∞) (c • μ n) := hm.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(ht.mono_measure (hν n)).mono_exponent hqp, ?_⟩
  have hx : eLpNorm X q (ν n) ≤ eLpNorm X (p : ℝ≥0∞) (c • μ n) :=
    (eLpNorm_le_eLpNorm_of_exponent_le hqp).trans (eLpNorm_mono_measure X (hν n))
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  apply (ENNReal.toReal_mono ht.eLpNorm_ne_top hx).trans
  rw [eLpNorm_smul_measure_of_ne_top (by simp) X c hm.aestronglyMeasurable,
    smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  simp only [c,ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_div,
    ENNReal.toReal_one,ENNReal.toReal_natCast,← Real.exp_mul]
  apply Real.exp_le_exp.mpr
  rw [mul_one_div]
  exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (order_ge h n) hL.le)

theorem small_of_tilt (hh : Scale h) [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} (hm : ∀ n, MemLp (X n) (order h n) (μ n))
    (hX : ∀ ν : ∀ n, Measure (Ω n), [∀ n, IsProbabilityMeasure (ν n)] → Tilt μ h ν →
      Tendsto (fun n => lpNorm (X n) 2 (ν n) / h n) atTop (𝓝 0)) :
    Small μ h X := by
  classical
  intro ε hε L hL
  let E n := {ω | ε*h n ≤ |X n ω|}
  let A n := Real.exp (-L * h n ^ 2) < (μ n).real (E n)
  let ν n := if A n then (μ n)[|toMeasurable (μ n) (E n)] else μ n
  have hpos (n) (ha : A n) : μ n (toMeasurable (μ n) (E n)) ≠ 0 := by
    rw [measure_toMeasurable]
    exact fun h₀ => by
      have : 0 < (μ n).real (E n) := (Real.exp_pos _).trans ha
      simp [measureReal_def,h₀] at this
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n => by
    dsimp [ν]
    split
    next ha => exact cond_isProbabilityMeasure (hpos n ha)
    next => infer_instance
  have hv : Tilt μ h ν := by
    apply tilt_of_density hh hL
    intro n
    have hc : 1 ≤ ENNReal.ofReal (Real.exp (L * h n ^ 2)) :=
      ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (by positivity))
    dsimp [ν]
    split
    next ha =>
      unfold ProbabilityTheory.cond
      rw [measure_toMeasurable]
      have h₁ : (μ n (E n))⁻¹ ≤ ENNReal.ofReal (Real.exp (L*h n ^ 2)) := by
        rw [← ENNReal.inv_le_inv,inv_inv,← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
          ← Real.exp_neg, ← neg_mul]
        exact (ENNReal.ofReal_le_of_le_toReal ha.le)
      exact fun s => by
        simp only [Measure.smul_apply,smul_eq_mul]
        exact mul_le_mul' h₁ (Measure.restrict_le_self s)
    next =>
      intro s
      rw [Measure.smul_apply,smul_eq_mul]
      exact le_mul_of_one_le_left (by simp) hc
  have hlim := hX ν hv
  obtain ⟨_,_,hT⟩ := hv
  filter_upwards [hlim.eventually (gt_mem_nhds hε),hT,hh.pos] with n hn ht hp
  by_contra! hbad
  have ha : A n := hbad
  have hmeas : NullMeasurableSet (E n) (μ n) :=
    nullMeasurableSet_le aemeasurable_const (hm n).aestronglyMeasurable.aemeasurable.norm
  have hmem : ∀ᵐ ω ∂ν n, ω ∈ E n := by
    rw [show ν n = (μ n)[|E n] by simp [ν,ha,cond_toMeasurable_eq]]
    exact ae_cond_mem₀ hmeas
  have hb : ∀ᵐ ω ∂ν n, ‖ε*h n‖ ≤ ‖X n ω‖ := by
    rw [Real.norm_of_nonneg (mul_nonneg hε.le hp.le)]
    exact hmem
  have hc := ENNReal.toReal_mono (ht 2 (by norm_num) (hm n)).1.eLpNorm_ne_top
    (eLpNorm_mono_ae (f := fun _ => ε*h n) aestronglyMeasurable_const hb)
  rw [toReal_eLpNorm,toReal_eLpNorm] at hc
  simp [Real.norm_of_nonneg (mul_nonneg hε.le hp.le)] at hc
  exact (not_lt_of_ge hc) ((div_lt_iff₀ hp).mp hn)

end ParticleReview.Moderate
