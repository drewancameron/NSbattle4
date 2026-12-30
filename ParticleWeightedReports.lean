module

public import ParticleWeightedPosterior
public import ParticleWeightedPowerContrast

/-! # Unbounded likelihood-weighted powers on the Lomax product

Both search rules return their original completed reports. These are
marginal distributional limits with one variance per statistic across
tracking selectors. No uniform integrability of the reported values is
asserted. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling Filter Topology
namespace ParticleReview.Intrinsic
open Menu

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {m : ℕ} {hm : 0 < m} {δ t H γ : ℝ}

/-- The centre parameter is the prior mean of the **weighted** mark.
The posterior centre is twice this number since the evidence is 1/2. -/
def WeightedLaws (D : Run ν down hm) (δ t : ℝ) (u : ℝ × Y → ℝ) (a : ℝ) : Prop :=
  ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ C, D.TracksWeight C (reference (prior ν) down) →
    let μ := targetLaw (Plateau.witness m hm) (prior ν)
    let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × Y) n → ℕ =>
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (D.mixed.targetTotal C n ζ (J n ζ) (fun y => up y * u y) - a))
        atTop id μ (gaussianReal 0 V.toNNReal) ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (D.mixed.targetPosterior C up u n ζ (J n ζ) - 2*a))
        atTop id μ (gaussianReal 0 W.toNNReal)
    R (D.mixed.targetIndex C up δ) ∧ ∀ b : ℕ → ℝ, (∃ s > t, ∀ᶠ n in atTop, s ≤ b n) →
      R (fun n => D.mixed.deadlineIndex C up δ (b n) n)

variable [MeasurableEq (ℝ × Y)] {D : Run ν down hm}

theorem RootApprox.reports {u : ℝ × Y → ℝ} (ha : RootApprox D H (fun x => up x * u x))
    (hu : Measurable u) (hδ : 0 < δ)
    (stop : D.MixStopped up (reference (prior ν) down) δ t) (ht : t < H) :
    WeightedLaws D δ t u (∫ y, up y * u y ∂prior ν) := by
  obtain ⟨V,hV,first⟩ := ha.total hδ stop ht
  obtain ⟨W,hW,second⟩ := ha.posterior hu hδ stop ht
  rw [up_mean ν,show (∫ y, up y * u y ∂prior ν) / (1/2) =
    2 * (∫ y, up y * u y ∂prior ν) by ring] at second
  exact ⟨V,W,hV,hW,fun C hC => ⟨⟨(first C hC).1,(second C hC).1⟩,
    fun b hb => ⟨(first C hC).2 b hb,(second C hC).2 b hb⟩⟩⟩

variable (D)

/-- The same crossing can be used before choosing the exponent or auxiliary mark. -/
theorem power_reports (hδ : 0 < δ) (stop : D.MixStopped up (reference (prior ν) down) δ t)
    (hγ : γ ∈ Ioo (0:ℝ) (1/2)) {g : Y → ℝ} (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1) :
    WeightedLaws D δ t (fun x => power γ x * g x.2)
      (∫ y, up y * (power γ y * g y.2) ∂prior ν) :=
  (root_weighted_power D (add_nonneg stop.positive.le zero_le_one) hγ hg bg).reports
    ((measurable_power γ).mul (hg.comp measurable_snd)) hδ stop (lt_add_one t)

theorem power_raw (hδ : 0 < δ) (stop : D.MixStopped up (reference (prior ν) down) δ t)
    (hγ : γ ∈ Ioo (0:ℝ) (1/2)) :
    WeightedLaws D δ t (power γ) (∫ y, up y * power γ y ∂prior ν) := by
  simpa only [mul_one] using power_reports D hδ stop hγ (g := fun _ => 1) measurable_const
    (fun _ => (abs_one (α := ℝ)).le)

theorem cylinder_power (D : Run signs down hm) (hδ : 0 < δ)
    (stop : D.MixStopped up (reference (prior signs) down) δ t)
    (hγ : γ ∈ Ioo (0:ℝ) (1/2)) (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ i, w i = -1 ∨ w i = 1) :
    WeightedLaws D δ t (fun x => power γ x * cylinderSign s w x.2)
      ((∫ x, up x * power γ x ∂prior signs) * (2 * (1/2)^s.card - 1)) := by
  rw [← (weighted_power_cylinder_mean s w hw hγ).2]
  exact power_reports D hδ stop hγ (measurable_cylinderSign s w)
    (fun y => (abs_cylinderSign s w y).le)

/-- A single fair bit gives an exact zero centre for both reports. -/
theorem bit_power (D : Run signs down hm) (hδ : 0 < δ)
    (stop : D.MixStopped up (reference (prior signs) down) δ t)
    (hγ : γ ∈ Ioo (0:ℝ) (1/2)) (i : ℕ) :
    WeightedLaws D δ t (fun x => power γ x * cylinderSign {i} (fun _ => 1) x.2) 0 := by
  simpa using cylinder_power D hδ stop hγ {i} (fun _ => 1) (fun _ => Or.inr rfl)

end ParticleReview.Intrinsic
