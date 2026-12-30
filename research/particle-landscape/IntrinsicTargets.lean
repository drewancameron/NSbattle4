-- Public acceptance checks for the physical product sampler and its unbounded posterior.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace IntrinsicTargets
open ParticleReview.Intrinsic ParticleReview.Menu
variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {m n : ℕ} {hm : 0 < m} {a δ : ℝ}

theorem orientations :
    RandomRank.scoreRank (prior ν) up = down ∧ RandomRank.scoreRank (prior ν) down = up ∧
    (prior ν).map up = unitDraw ∧ (prior ν).map down = unitDraw :=
  ⟨up_rank ν,down_rank ν,up_map ν,down_map ν⟩

theorem tail (ha : 0 < a) :
    (¬ IntegrableOn position {x | down x < a} (prior ν)) ∧
    (¬ IntegrableOn (fun x => position x ^ 2) {x | down x < a} (prior ν)) :=
  ⟨lomax_not_integrableOn ν ha,lomax_not_integrableOn_sq ν ha⟩

theorem posterior_integrability :
    (¬ Integrable (fun x => up x * position x) (prior ν)) ∧
    Integrable (fun x => down x * position x) (prior ν) ∧
    (∫ x, down x * position x ∂prior ν) / (∫ x, down x ∂prior ν) = 1 ∧
    ¬ Integrable (fun x => down x * position x ^ 2) (prior ν) :=
  ⟨(position_divergence ν).1,(position_centre ν).1,(position_centre ν).2,(position_divergence ν).2⟩

theorem construction [StandardBorelSpace Y] (ht : 0 < m) :
    ∃ D : Run ν down ht, D.MixComparison up (increasing ν).fitted (reference (prior ν) down) ∧
      ∀ {b : ℝ}, b ∈ Ioo (0:ℝ) 1 →
        D.MixStopped up (reference (prior ν) down) (tolerance b) (-Real.log b) :=
  sampler ν (increasing ν) ht

theorem fit_and_clock (X : Label n → ℝ × Y) (o : OrderCode n) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((increasing ν).fitted.c n k X o : ℝ) = physicalMean down down X o ∧
    (reference (prior ν) down t : ℝ) = r t / 2 :=
  ⟨fit_eq Intrinsic.measurable_down (increasing ν).range k X o,reference_eq Intrinsic.measurable_down (down_map ν) ht⟩

theorem at_strict_hit [MeasurableEq (ℝ × Y)] (D : Run ν down hm) (ha : a ∈ Ioo (0:ℝ) 1)
    (ε : ℝ) (he : 0 < ε) :
    let C := (increasing ν).fitted
    Tendsto (fun n => targetLaw (Plateau.witness m hm) (prior ν) n {ζ |
      ε ≤ |(D.nextWeight C n ζ (D.mixed.targetIndex C up (tolerance a) n ζ) : ℝ) - a/2|})
      atTop (𝓝 0) :=
  (increasing ν).next D ha ε he

set_option maxHeartbeats 600000 in
theorem conditional_walk (D : Run ν down hm) (k : ℕ)
    (X : Label n → ℝ × Y) (o : OrderCode n) (i : Fin (n+1)) :
    let v := victimRank down X o
    (Measure.pi fun _ : Fin m => (Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
      (fun e => D.mixed.targetEventBirth (increasing ν).fitted k X (o,i,e)) =
      (accepted radial ν tailRank (down (X v)) ((increasing ν).fitted.c n k X o) ^ m)
        (X (v.succAbove i)) :=
  birth_law (z := tailRank) (μ := radial) (ν := ν) (hm := hm) D measurable_tailRank (increasing ν).fitted k X o i

theorem average_parent (D : Run ν down hm) (k : ℕ)
    (X : Label n → ℝ × Y) (o : OrderCode n) {B : Set Y} (hB : MeasurableSet B) :
    fittedBirth D k X o B =
      ν.real B + (1 - physicalMean down down X o * down (X (victimRank down X o)))^m *
        (physicalMean down (fun x => B.indicator (fun _ => (1:ℝ)) x.2) X o - ν.real B) :=
  fitted_birth_snd D k X o hB

theorem support (D : Run coin down hm) (k : ℕ) (X : Label n → ℝ × ℝ)
    (o : OrderCode n) (i : Fin (n+1)) (hx : X ((victimRank down X o).succAbove i) ∈ rays) :
    (prior coin ⟂ₘ volume) ∧ prior coin rays = 1 ∧
    ((Measure.pi fun _ : Fin m => (Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
      (fun e => D.mixed.targetEventBirth (increasing coin).fitted k X (o,i,e))) rays = 1 :=
  ⟨prior_singular,prior_rays,fitted_birth_rays D k X o i hx⟩

theorem no_floor (D : Run coin down hm) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ A : Set (Label n → ℝ × ℝ), MeasurableSet A ∧
      0 < (Measure.pi fun _ : Label n => prior coin).real A ∧
      ∀ X ∈ A, (∀ i, X i ∈ rays ∧ (X i).2 = -1) ∧
        ∀ o : OrderCode n, 0 < fittedBirth D 0 X o {1} ∧ fittedBirth D 0 X o {1} < ε :=
  bright_reentry_rare D hε n

theorem cylinder_birth (D : Run signs down hm) (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ i, w i = -1 ∨ w i = 1) (k : ℕ) (X : Label n → ℝ × (ℕ → ℝ)) (o : OrderCode n)
    (hmiss : ∀ i : Fin (n+1), (X ((victimRank down X o).succAbove i)).2 ∉ cylinder s w) :
    fittedBirth D k X o (cylinder s w) = (1/2)^s.card *
      (1 - (1 - physicalMean down down X o * down (X (victimRank down X o)))^m) ∧
    0 < fittedBirth D k X o (cylinder s w) :=
  cylinder_reentry s w D hw k X o hmiss

/-- Two separate variances at a common crossing for the sign cylinder. -/
theorem cylinder_reports (D : Run signs down hm) (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ i, w i = -1 ∨ w i = 1) (hδ : 0 < δ) :
    ∃ t V W : ℝ, D.MixStopped up (reference (prior signs) down) δ t ∧ 0 ≤ V ∧ 0 ≤ W ∧
      ∀ C, C = (increasing signs).fitted ∨ C = clock _ (reference (prior signs) down) →
        let μ := targetLaw (Plateau.witness m hm) (prior signs)
        let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × (ℕ → ℝ)) n → ℕ =>
          Mix.Report μ (fun n ζ => D.mixed.targetTotal C n ζ (J n ζ) (cylinderMark s w)) ((1/2)^s.card) V ∧
          Mix.Report μ (fun n ζ => D.mixed.targetPosterior C up (cylinderMark s w) n ζ (J n ζ)) ((1/2)^s.card) W
        R (D.mixed.targetIndex C up δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
          R (fun n => D.mixed.deadlineIndex C up δ (H n) n) := by
  have h := (increasing signs).reports D hδ (cylinderMark_measurable s w) ⟨1,cylinderMark_bound s w⟩
  rw [cylinderMark_mean s w hw,cylinderMark_up s w hw] at h
  exact h

omit [MeasurableSpace Y] in
theorem numerator {f : ℝ × Y → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C * (1 + position x)) :
    ∀ x, |down x * f x| ≤ C := weighted_bound hf

theorem negative_moment (hn : 16 ≤ population n) :
    let P := Measure.pi fun _ : Label n => prior ν
    let X := fun x : Label n → ℝ × Y => (((∑ i, down (x i)) / population n)⁻¹)^8
    (∀ᵐ x ∂P, 0 < (∑ i, down (x i)) / population n) ∧ Integrable X P ∧
      (∫ x, X x ∂P) ≤ Real.exp 16 :=
  inverse_eighth Intrinsic.measurable_down (down_map ν) n hn

theorem first_position [MeasurableEq (ℝ × Y)] (D : Run ν up hm) (ha : a ∈ Ioo (0:ℝ) 1) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, C = (decreasing ν).fitted ∨ C = clock _ (reference (prior ν) up) →
      let μ := targetLaw (Plateau.witness m hm) (prior ν)
      let X := fun n ζ => D.mixed.targetPosterior C down position n ζ
        (D.mixed.targetIndex C down (tolerance a) n ζ)
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (X n ζ - 1)) atTop id μ
        (gaussianReal 0 V.toNNReal) ∧ Mix.Report μ (fun n ζ => cap n (X n ζ)) 1 V := by
  obtain ⟨V,hV,both⟩ := position_reports ν D ha
  exact ⟨V,hV,fun C hC => (both C hC).1⟩

/-- The raw posterior with a logarithmic search deadline, at centre one. -/
theorem log_deadline [MeasurableEq (ℝ × Y)] (D : Run ν up hm) (ha : a ∈ Ioo (0:ℝ) 1) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, C = (decreasing ν).fitted ∨ C = clock _ (reference (prior ν) up) →
      let μ := targetLaw (Plateau.witness m hm) (prior ν)
      let X := fun n ζ => D.mixed.targetPosterior C down position n ζ
        (D.mixed.deadlineIndex C down (tolerance a) (Real.log (population n)) n ζ)
      Mix.Report μ X 1 V := by
  have hl := Real.tendsto_log_atTop.comp Growing.population_tendsto
  obtain ⟨V,hV,both⟩ := position_reports ν D ha
  refine ⟨V,hV,fun C hC => ?_⟩
  have hh : ∃ b > -Real.log a, ∀ᶠ n in atTop, b ≤ Real.log (population n) :=
    ⟨_,lt_add_one _,hl.eventually (eventually_ge_atTop _)⟩
  exact ((both C hC).2 (fun n => Real.log (population n)) hh).2
    ⟨1,zero_lt_one,Eventually.of_forall fun _ => by simp⟩

theorem conditional_score (D : Run ν up hm) (C : Selector (ℝ × Y) Mix.Weight)
    (n k : ℕ) (X : Label n → ℝ × Y) {f : ℝ → ENNReal}
    (hf : Measurable f) (hdec : ∀ u v : ℝ, 0 < u → u ≤ v → f v ≤ f u) :
    (∫⁻ b, f (down (D.mixed.targetEventBirth C k X b))
      ∂eventLaw (Plateau.witness m hm).toSamplerData n) ≤ ∫⁻ u, f u ∂unitDraw :=
  birth_dominates D C n k X hf hdec

theorem any_index (D : Run ν up hm) (C : Selector (ℝ × Y) Mix.Weight)
    (hn : 16 ≤ population n)
    {J : TargetNoise (Plateau.witness m hm) (ℝ × Y) n → ℕ} (hJ : Measurable J) :
    let Z := fun ζ => D.mixed.targetTotal C n ζ (J ζ) down
    let P := targetLaw (Plateau.witness m hm) (prior ν) n
    (∀ ζ, 0 < Z ζ) ∧ Integrable (fun ζ => (Z ζ)⁻¹ ^ 8) P ∧
      (∫ ζ, (Z ζ)⁻¹ ^ 8 ∂P) ≤ Real.exp 40 :=
  down_inverse D C n hn hJ

/-- The same V across both selectors, both searches and all admissible deadlines. -/
theorem original_position [MeasurableEq (ℝ × Y)] (D : Run ν up hm) (hδ : 0 < δ) :
    ∃ t V : ℝ, D.MixStopped down (reference (prior ν) up) δ t ∧ 0 ≤ V ∧
      ∀ C, C = (decreasing ν).fitted ∨ C = clock _ (reference (prior ν) up) →
        let μ := targetLaw (Plateau.witness m hm) (prior ν)
        let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × Y) n → ℕ =>
          Mix.Report μ (fun n ζ => D.mixed.targetPosterior C down position n ζ (J n ζ)) 1 V
        R (D.mixed.targetIndex C down δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
          R (fun n => D.mixed.deadlineIndex C down δ (H n) n) :=
  position_raw D hδ

theorem linear [MeasurableEq (ℝ × Y)] (D : Run ν up hm) (hδ : 0 < δ)
    {f : ℝ × Y → ℝ} (hf : Measurable f) {B : ℝ} (bf : ∀ x, |f x| ≤ B * (1 + position x)) :
    ∃ t V : ℝ, D.MixStopped down (reference (prior ν) up) δ t ∧ 0 ≤ V ∧
      ∀ C, C = (decreasing ν).fitted ∨ C = clock _ (reference (prior ν) up) →
        let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × Y) n → ℕ =>
          Mix.Report (targetLaw (Plateau.witness m hm) (prior ν))
            (fun n ζ => D.mixed.targetPosterior C down f n ζ (J n ζ))
            ((∫ x, down x * f x ∂prior ν) / (∫ x, down x ∂prior ν)) V
        R (D.mixed.targetIndex C down δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
          R (fun n => D.mixed.deadlineIndex C down δ (H n) n) := by
  obtain ⟨t,stop⟩ := ((decreasing ν).compare D).stopped hδ
  obtain ⟨V,hV,both⟩ := linear_reports D hδ stop hf bf
  exact ⟨t,V,stop,hV,both⟩

#print axioms orientations
#print axioms tail
#print axioms posterior_integrability
#print axioms construction
#print axioms fit_and_clock
#print axioms at_strict_hit
#print axioms conditional_walk
#print axioms average_parent
#print axioms support
#print axioms no_floor
#print axioms cylinder_birth
#print axioms cylinder_reports
#print axioms numerator
#print axioms negative_moment
#print axioms first_position
#print axioms log_deadline
#print axioms conditional_score
#print axioms any_index
#print axioms original_position
#print axioms linear

end IntrinsicTargets
