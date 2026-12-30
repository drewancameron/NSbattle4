-- Public contracts for genuinely unbounded likelihood-weighted marks.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace WeightedTargets
open ParticleReview.Intrinsic ParticleReview.Menu

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {m n : ℕ} {hm : 0 < m} {δ γ H t ε : ℝ}

theorem unbounded (hγ : 0 < γ) (B c : ℝ) :
    0 < (prior ν) {x | B < up x * position x ^ γ} ∧
    0 < (prior ν) {x | B < up x * (position x ^ γ - c)} :=
  ⟨weighted_power_tail ν hγ B,weighted_power_contrast_tail ν hγ c B⟩

theorem threshold (hγ : 0 < γ) (c : ℝ) :
    (Integrable (fun x => (up x * position x ^ γ)^2) (prior ν) ↔ γ < 1/2) ∧
    (Integrable (fun x => (up x * (position x ^ γ - c))^2) (prior ν) ↔ γ < 1/2) :=
  ⟨weighted_power_sq_iff ν hγ,weighted_power_contrast_sq_iff ν hγ c⟩

theorem signed (s : Finset ℕ) (w : ℕ → ℝ) (hs : s.Nonempty) (hw : ∀ i, w i = -1 ∨ w i = 1)
    (hγ : 0 < γ) (B : ℝ) :
    let F := fun x => up x * (position x ^ γ * cylinderSign s w x.2)
    0 < (prior signs) {x | B < F x} ∧ 0 < (prior signs) {x | F x < -B} ∧
      (Integrable (fun x => F x ^ 2) (prior signs) ↔ γ < 1/2) := by
  obtain ⟨hp,hn⟩ := weighted_power_cylinder_tails s w hs hw hγ B
  exact ⟨hp,hn,weighted_power_cylinder_sq_iff s w hγ⟩

theorem initial {F : ℝ × Y → ℝ} (hf : Measurable F) (hi : Integrable F (prior ν))
    (hz : (∫ x, F x ∂prior ν) = 0) (h2 : Integrable (fun x => F x ^ 2) (prior ν)) (n : ℕ) :
    (∫ X, ((∑ i, F (X i))^2 + ∑ i, F (X i)^2) ∂Measure.pi fun _ : Label n => prior ν) =
      2 * population n * (∫ x, F x ^ 2 ∂prior ν) :=
  (initial_energy hf hi hz h2 n).2

variable {ν} (D : Run ν down hm)

theorem uniform_bound (C : Selector (ℝ × Y) Mix.Weight) (hH : 0 ≤ H)
    {f : ℝ → ℝ} {g : Y → ℝ} (hf : Measurable f) (hi : Integrable f radial)
    (h0 : (∫ t, f t ∂radial) = 0) (h2 : Integrable (fun t => f t ^ 2) radial)
    (hs : ∀ t, r H / 4 ≤ tailRank t → f t = 0) (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1)
    (hε : 0 < ε) (n : ℕ) :
    let P := targetLaw (Plateau.witness m hm) (prior ν) n
    P.real {ζ | ∃ j ≤ completed n H, ε ≤ |Real.sqrt (population n) *
      D.mixed.targetTotal C n ζ j (fun x => f x.1 * g x.2)|} ≤
      P.real {ζ | ∃ k ≤ completed n H, ∃ o : OrderCode n,
        let X := D.mixed.targetLive C n ζ k
        down (X (victimRank down X o)) < r H / 4} +
      Real.exp (4*H) * (2 + m) * (∫ t, f t ^ 2 ∂radial) / ε^2 :=
  tail_bound D C hH hf hi h0 h2 hs hg bg hε n

variable [MeasurableEq (ℝ × Y)]

theorem general_product (hH : 0 ≤ H) {f : ℝ → ℝ} {g : Y → ℝ} (hf : Measurable f)
    (h2 : Integrable (fun x => f x ^ 2) radial)
    (hb : ∃ B : ℝ, ∀ t, r H / 4 ≤ tailRank t → |f t| ≤ B)
    (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1) :
    RootApprox D H (fun x => f x.1 * g x.2) :=
  root_product D hH hf h2 hb hg bg

/-- The truncation level comes before the population and covers index zero. -/
theorem all_rows (hH : 0 ≤ H) (hγ : γ ∈ Ioo (0:ℝ) (1/2))
    {g : Y → ℝ} (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1) :
    let F := fun x => up x * (position x ^ γ * g x.2)
    ∃ v : ℕ → ℝ × Y → ℝ, (∀ k, Measurable (v k)) ∧
      (∀ k, ∃ B : ℝ, ∀ x, |v k x| ≤ B) ∧
      (∀ k, (∫ y, v k y ∂prior ν) = ∫ y, F y ∂prior ν) ∧
      ∀ C : Selector (ℝ × Y) Mix.Weight, ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
        ∀ᶠ k in atTop, ∀ n, (targetLaw (Plateau.witness m hm) (prior ν) n).real
          {ζ | ∃ j ≤ completed n H, ε ≤ |Real.sqrt (population n) *
            D.mixed.targetTotal C n ζ j (F - v k)|} ≤ η :=
  (root_weighted_power D hH hγ hg bg).2.2

theorem weighted_contrast (hH : 0 ≤ H) (hγ : γ ∈ Ioo (0:ℝ) (1/2))
    {g : Y → ℝ} (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1) :
    let u := fun x => position x ^ γ * g x.2
    let Z := ∫ x, up x ∂prior ν
    let c := (∫ x, up x * u x ∂prior ν) / Z
    let F := fun x => up x * (u x - c) / Z
    RootApprox D H F ∧ (∫ x, F x ∂prior ν) = 0 :=
  (root_weighted_power D hH hγ hg bg).contrast

theorem radial_reports (hδ : 0 < δ) (hγ : γ ∈ Ioo (0:ℝ) (1/2)) :
    ∃ t, D.MixStopped up (reference (prior ν) down) δ t ∧
      WeightedLaws D δ t (fun x => position x ^ γ) (∫ y, up y * position y ^ γ ∂prior ν) := by
  obtain ⟨t,stop⟩ := ((increasing ν).compare D).stopped hδ
  exact ⟨t,stop,power_raw D hδ stop hγ⟩

/-- Same variances for each rule's own hit and deadlines. -/
theorem both_rules (hδ : 0 < δ) (stop : D.MixStopped up (reference (prior ν) down) δ t)
    (hγ : γ ∈ Ioo (0:ℝ) (1/2)) {g : Y → ℝ} (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1) :
    let u := fun x => position x ^ γ * g x.2
    let a := ∫ y, up y * u y ∂prior ν
    ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ C, C = (increasing ν).fitted ∨
        C = clock _ (reference (prior ν) down) →
      let μ := targetLaw (Plateau.witness m hm) (prior ν)
      let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × Y) n → ℕ =>
        TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
          (D.mixed.targetTotal C n ζ (J n ζ) (fun y => up y * u y) - a))
          atTop id μ (gaussianReal 0 V.toNNReal) ∧
        TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
          (D.mixed.targetPosterior C up u n ζ (J n ζ) - a / (∫ y, up y ∂prior ν)))
          atTop id μ (gaussianReal 0 W.toNNReal)
      R (D.mixed.targetIndex C up δ) ∧ ∀ b : ℕ → ℝ, (∃ s > t, ∀ᶠ n in atTop, s ≤ b n) →
        R (fun n => D.mixed.deadlineIndex C up δ (b n) n) := by
  intro u a
  obtain ⟨V,W,hV,hW,both⟩ := power_reports D hδ stop hγ hg bg
  rw [up_mean ν,show a / (1/2) = 2*a by ring]
  refine ⟨V,W,hV,hW,?_⟩
  rintro C (rfl | rfl)
  · exact both _ ((increasing ν).compare D).fitted
  · exact both _ ((increasing ν).compare D).reference

theorem fair_bit (D : Run signs down hm) (hδ : 0 < δ)
    (stop : D.MixStopped up (reference (prior signs) down) δ t)
    (hγ : γ ∈ Ioo (0:ℝ) (1/2)) (i : ℕ) :
    WeightedLaws D δ t (fun x => position x ^ γ * cylinderSign {i} (fun _ => 1) x.2) 0 :=
  bit_power D hδ stop hγ i

theorem common_sampler [StandardBorelSpace Y] (hm : 0 < m) (ν : Measure Y)
    [IsProbabilityMeasure ν] :
    ∃ D : Run ν down hm, ∀ δ : ℝ, 0 < δ → ∃ t,
      D.MixStopped up (reference (prior ν) down) δ t ∧
      ∀ γ ∈ Ioo (0:ℝ) (1/2), ∀ g : Y → ℝ, Measurable g → (∀ y, |g y| ≤ 1) →
        WeightedLaws D δ t (fun x => position x ^ γ * g x.2)
          (∫ y, up y * (position y ^ γ * g y.2) ∂prior ν) := by
  obtain ⟨D,h,_⟩ := sampler ν (increasing ν) hm
  refine ⟨D,fun δ hδ => ?_⟩
  obtain ⟨t,stop⟩ := h.stopped hδ
  exact ⟨t,stop,fun _ hγ _ hg bg => power_reports D hδ stop hγ hg bg⟩

#print axioms unbounded
#print axioms threshold
#print axioms signed
#print axioms initial
#print axioms uniform_bound
#print axioms general_product
#print axioms all_rows
#print axioms weighted_contrast
#print axioms radial_reports
#print axioms both_rules
#print axioms fair_bit
#print axioms common_sampler

end WeightedTargets
