module

public import ParticleIntrinsicReentry

/-! # Finite sign patterns in a sequence-valued state

The auxiliary variable is an entire sequence of independent fair signs.
A cylinder fixes any finite list of distinct coordinates. Its probability
is unchanged by weighting with the increasing radial score. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Intrinsic
open Menu

def signs : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => coin)

instance : IsProbabilityMeasure signs := by unfold signs; infer_instance

/-- The sequence space admits the fitted physical sampler with a single
choice of lift for all tolerances. -/
theorem sequence_sampler {m : ℕ} (hm : 0 < m) :
    ∃ D : Run signs down hm,
      D.MixComparison up (increasing signs).fitted (reference (prior signs) down) ∧
      ∀ {a : ℝ}, a ∈ Ioo (0:ℝ) 1 →
        D.MixStopped up (reference (prior signs) down) (tolerance a) (-Real.log a) :=
  sampler signs (increasing signs) hm

variable (s : Finset ℕ) (w : ℕ → ℝ)

def cylinder : Set (ℕ → ℝ) := {x | ∀ i ∈ s, x i = w i}

private theorem cylinder_eq : cylinder s w = Set.pi (↑s : Set ℕ) (fun i => {w i}) := rfl

theorem measurableSet_cylinder : MeasurableSet (cylinder s w) := by
  rw [cylinder_eq]
  exact MeasurableSet.pi s.countable_toSet fun _ _ => measurableSet_singleton _

theorem signs_mass (hw : ∀ i, w i = -1 ∨ w i = 1) :
    signs.real (cylinder s w) = (1/2)^s.card := by
  rw [measureReal_def,signs,cylinder_eq,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),ENNReal.toReal_prod]
  refine (Finset.prod_congr rfl (g := fun _ => (1:ℝ)/2) (fun i _ => ?_)).trans (by simp)
  change coin.real {w i} = 1/2
  rcases hw i with h|h
  · rw [h,coin_minus]
  · rw [h,coin_plus]

def cylinderMark (x : ℝ × (ℕ → ℝ)) := (cylinder s w).indicator (fun _ => (1:ℝ)) x.2

theorem cylinderMark_measurable : Measurable (cylinderMark s w) :=
  (measurable_const.indicator (measurableSet_cylinder s w)).comp measurable_snd

theorem cylinderMark_bound (x : ℝ × (ℕ → ℝ)) : |cylinderMark s w x| ≤ 1 := by
  unfold cylinderMark
  by_cases hx : x.2 ∈ cylinder s w <;> simp [hx]

theorem cylinderMark_mean (hw : ∀ i, w i = -1 ∨ w i = 1) :
    (∫ x, cylinderMark s w x ∂prior signs) = (1/2)^s.card := by
  unfold cylinderMark prior
  rw [integral_fun_snd ((cylinder s w).indicator (fun _ => (1:ℝ))),probReal_univ,one_smul,
    integral_indicator_const _ (measurableSet_cylinder s w),signs_mass s w hw,smul_eq_mul,mul_one]

theorem cylinderMark_up (hw : ∀ i, w i = -1 ∨ w i = 1) :
    (∫ x, up x * cylinderMark s w x ∂prior signs) / (∫ x, up x ∂prior signs) = (1/2)^s.card := by
  let f := fun t : ℝ => 1 - 1 / (1 + max 0 t)
  apply (div_eq_iff ((increasing signs).positive.ne')).mpr
  change (∫ x, f x.1 * (cylinder s w).indicator (fun _ => (1:ℝ)) x.2 ∂radial.prod signs) =
    (1/2)^s.card * (∫ x, f x.1 ∂radial.prod signs)
  rw [integral_prod_mul f ((cylinder s w).indicator (fun _ => (1:ℝ))),
    integral_indicator_const _ (measurableSet_cylinder s w),signs_mass s w hw,
    smul_eq_mul,mul_one,integral_fun_fst f,probReal_univ,one_smul,mul_comm]

/-- Exact one-birth reentry probability for a pattern missing from all
surviving sequences. The pattern length enters only through its fair mass. -/
theorem cylinder_reentry {m n : ℕ} {hm : 0 < m} (D : Run signs down hm)
    (hw : ∀ i, w i = -1 ∨ w i = 1) (k : ℕ)
    (X : Label n → ℝ × (ℕ → ℝ)) (o : OrderCode n)
    (hmiss : ∀ i : Fin (n+1), (X ((victimRank down X o).succAbove i)).2 ∉ cylinder s w) :
    fittedBirth D k X o (cylinder s w) = (1/2)^s.card *
      (1 - (1 - physicalMean down down X o * down (X (victimRank down X o)))^m) ∧
    0 < fittedBirth D k X o (cylinder s w) := by
  rw [← signs_mass s w hw]
  exact fitted_reentry D k X o (measurableSet_cylinder s w)
    (by rw [signs_mass s w hw]; positivity) hmiss

end ParticleReview.Intrinsic
