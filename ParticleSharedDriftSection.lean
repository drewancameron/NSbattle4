module

public import ParticlePoolLimit
public import ParticleSlicePool

/-! # Positive births through one shared auxiliary draw

Fix the auxiliary value. A set of positive scores inside the strict cut
keeps at least its own section mass under the exact conditional redraw,
because conditioning on the cut can only raise it. A null section keeps
the seed and has no such mass. The finite pool keeps the fraction
m/(m+1). Neither bound uses a lower bound on the section mass of the cut.
Averaging over the auxiliary draw gives the drift of both transitions.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Shared
open Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {z L : X → ℝ} {a : ℝ} {S P : Set X} {x : X}

section Fixed
variable (μ : Measure X) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem mass_eq (hz : Measurable z) (a : ℝ) :
    mass μ z a = μ.real {x | z x < a} :=
  integral_indicator_one (measurableSet_lt hz measurable_const)

theorem measurable_positive (hL : Measurable L) :
    Measurable (fun y => if 0 < L y then (1:ℝ) else 0) :=
  Measurable.ite (measurableSet_lt measurable_const hL) measurable_const measurable_const

omit [MeasurableSpace X] in
theorem abs_positive (L : X → ℝ) (y : X) :
    |if 0 < L y then (1:ℝ) else 0| ≤ 1 := by
  split <;> simp

omit [MeasurableSpace X] in
theorem abs_outside (S : Set X) (y : X) :
    |Sᶜ.indicator (fun _ => (1:ℝ)) y| ≤ 1 := by
  unfold Set.indicator
  split <;> simp

/-- The part of the strict cut with positive score has at least the mass
of any set of positive scores inside the cut. -/
theorem cut_lower (hz : Measurable z) (hL : Measurable L) (hP : MeasurableSet P)
    (hp : ∀ y ∈ P, 0 < L y ∧ z y < a) :
    μ.real P ≤ ∫ y, if z y < a then (if 0 < L y then (1:ℝ) else 0) else 0 ∂μ := by
  have hm : Measurable (fun y => if z y < a then (if 0 < L y then (1:ℝ) else 0) else 0) :=
    Measurable.ite (measurableSet_lt hz measurable_const) (measurable_positive hL)
      measurable_const
  rw [← integral_indicator_one hP]
  refine integral_mono ((integrable_const (1:ℝ)).indicator hP)
    (.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)) fun y => ?_
  · rw [Real.norm_eq_abs]
    split
    · exact abs_positive L y
    · simp
  · by_cases hy : y ∈ P
    · simp [Set.indicator,hy,(hp y hy).1,(hp y hy).2]
    · simp only [Set.indicator,hy,ite_false]
      split
      · exact ite_nonneg zero_le_one le_rfl
      · exact le_rfl

omit [IsProbabilityMeasure μ] in
/-- The exact section stays in a set carrying the whole section and the seed. -/
theorem sectionMean_null (hx : x ∈ S) (hμ : μ Sᶜ = 0) :
    sectionMean μ z a (Sᶜ.indicator fun _ => (1:ℝ)) x = 0 := by
  unfold sectionMean
  split
  · exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx) _
  · have he : (fun y => if z y < a then Sᶜ.indicator (fun _ => (1:ℝ)) y else 0) =ᵐ[μ] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ] with y hy
      simp [Set.indicator,hy]
    rw [integral_eq_zero_of_ae he,zero_div]

/-- Conditioning on the cut does not lower the mass of positive scores
inside it. A null section is harmless because that mass is then zero. -/
theorem sectionMean_lower (hz : Measurable z) (hL : Measurable L) (hP : MeasurableSet P)
    (hp : ∀ y ∈ P, 0 < L y ∧ z y < a) (x : X) :
    μ.real P ≤ sectionMean μ z a (fun y => if 0 < L y then (1:ℝ) else 0) x := by
  have hc := cut_lower μ hz hL hP hp
  have hq : μ.real P ≤ mass μ z a := by
    rw [mass_eq μ hz a]
    exact measureReal_mono fun y hy => (hp y hy).2
  unfold sectionMean
  split
  next h =>
    rw [h] at hq
    exact hq.trans (ite_nonneg zero_le_one le_rfl)
  next h =>
    have h1 : mass μ z a ≤ 1 := by
      rw [mass_eq μ hz a]
      exact measureReal_le_one
    have h0 : 0 < mass μ z a := lt_of_le_of_ne (by
      rw [mass_eq μ hz a]
      exact measureReal_nonneg) (Ne.symm h)
    rw [le_div_iff₀ h0]
    exact (mul_le_of_le_one_right measureReal_nonneg h1).trans hc

/-- The finite pool also stays in a set carrying the section and the seed. -/
theorem op_null (m : ℕ) (hz : Measurable z) (hS : MeasurableSet S) (hx : x ∈ S)
    (hμ : μ Sᶜ = 0) : op μ m z a (Sᶜ.indicator fun _ => (1:ℝ)) x = 0 := by
  have hf : Measurable (Sᶜ.indicator fun _ : X => (1:ℝ)) :=
    measurable_const.indicator hS.compl
  have he : (fun y => if z y < a then Sᶜ.indicator (fun _ => (1:ℝ)) y else 0) =ᵐ[μ] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ] with y hy
    simp [Set.indicator,hy]
  rw [op_eq μ m hz hf (abs_outside S) a x,integral_eq_zero_of_ae he,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),mul_zero,mul_zero,add_zero]

/-- Each fresh candidate with positive score inside the cut has at least
one vote out of m + 1, whatever the seed and the other candidates. -/
theorem op_lower (m : ℕ) (hz : Measurable z) (hL : Measurable L) (hP : MeasurableSet P)
    (hp : ∀ y ∈ P, 0 < L y ∧ z y < a) (x : X) :
    (m:ℝ) / (m+1) * μ.real P ≤ op μ m z a (fun y => if 0 < L y then (1:ℝ) else 0) x := by
  let f (y : X) := if 0 < L y then (1:ℝ) else 0
  let g (y : X) := if z y < a then f y else 0
  have hf : Measurable f := measurable_positive hL
  have hb (y : X) : |f y| ≤ 1 := abs_positive L y
  have h0 (y : X) : 0 ≤ f y := ite_nonneg zero_le_one le_rfl
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hg : Integrable g μ := hi.indicator (measurableSet_lt hz measurable_const)
  have hmp (i : Fin m) := measurePreserving_eval (fun _ : Fin m => μ) i
  have hgi (i : Fin m) : Integrable (fun y : Fin m → X => g (y i)) (Measure.pi fun _ => μ) :=
    ((hmp i).integrable_comp hg.aestronglyMeasurable).mpr hg
  have hge (i : Fin m) :
      (∫ y : Fin m → X, g (y i) ∂Measure.pi fun _ => μ) = ∫ y, g y ∂μ := by
    conv_rhs => rw [← (hmp i).map_eq]
    rw [integral_map (hmp i).measurable.aemeasurable
      (by rw [(hmp i).map_eq]; exact hg.aestronglyMeasurable)]
  have hc : μ.real P ≤ ∫ y, g y ∂μ := cut_lower μ hz hL hP hp
  calc
    (m:ℝ) / (m+1) * μ.real P ≤ (m:ℝ) / (m+1) * ∫ y, g y ∂μ :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = ∫ y : Fin m → X, (∑ i, g (y i)) / ((m:ℝ)+1) ∂Measure.pi fun _ => μ := by
      rw [integral_div, integral_finsetSum _ fun i _ => hgi i]
      simp only [hge,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine integral_mono ((integrable_finsetSum _ fun i _ => hgi i).div_const _)
        (integrable_avg μ m hz hf hb a x) fun y => ?_
      have hd : (1:ℝ) + (∑ i, if z (y i) < a then (1:ℝ) else 0) ≤ m + 1 := by
        have h : (∑ i, if z (y i) < a then (1:ℝ) else 0) ≤ ∑ _ : Fin m, (1:ℝ) :=
          Finset.sum_le_sum fun i _ => by split <;> simp
        simpa [add_comm] using add_le_add_right h 1
      have hn : 0 ≤ ∑ i, g (y i) :=
        Finset.sum_nonneg fun i _ => ite_nonneg (h0 _) le_rfl
      exact (div_le_div_of_nonneg_left hn (denom_pos z a y) hd).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left (h0 x)) (denom_pos z a y).le)

end Fixed

/-- What the waiting argument needs from a one-step transition acting on
bounded tests. The transition never leaves a set carrying the seed and
almost every section. Its positive births have at least the fraction r of
the averaged section mass of positive scores inside the cut. -/
structure Drift (D : Kernel X W) (Q : Kernel W X) (z : X → ℝ)
    (T : ℝ → (X → ℝ) → X → ℝ) (r : ℝ) : Prop where
  null : ∀ {S : Set X}, MeasurableSet S → ∀ (a : ℝ) {x : X}, x ∈ S →
    (∀ᵐ w ∂D x, Q w Sᶜ = 0) → T a (Sᶜ.indicator fun _ => (1:ℝ)) x = 0
  lower : ∀ {L : X → ℝ} {P : Set X}, Measurable L → MeasurableSet P → ∀ (a : ℝ) (x : X),
    (∀ y ∈ P, 0 < L y ∧ z y < a) →
    r * ∫ w, (Q w).real P ∂D x ≤ T a (fun y => if 0 < L y then (1:ℝ) else 0) x

theorem integrable_section (D : Kernel X W) [IsMarkovKernel D] (Q : Kernel W X)
    [IsMarkovKernel Q] (hP : MeasurableSet P) (x : X) :
    Integrable (fun w => (Q w).real P) (D x) :=
  .of_bound (Q.measurable_coe hP).ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)

variable {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]

/-- The exact conditional redraw through one auxiliary draw keeps the
whole averaged positive section mass. -/
theorem Drift.exact (hz : Measurable z) : Drift D Q z (sectionStep D Q z) 1 where
  null := fun {S} _ a {x} hx hc => by
    unfold sectionStep
    exact integral_eq_zero_of_ae (hc.mono fun w hw => sectionMean_null (Q w) hx hw)
  lower := fun {L} {P} hL hP a x hp => by
    have hf := measurable_positive hL
    have hi : Integrable (fun w => sectionMean (Q w) z a
        (fun y => if 0 < L y then (1:ℝ) else 0) x) (D x) :=
      .of_bound ((measurable_sectionMean Q hz hf a).comp
        measurable_prodMk_left).aestronglyMeasurable 1 (ae_of_all _ fun w => by
          rw [Real.norm_eq_abs]
          exact abs_sectionMean_le (Q w) hz (abs_positive L) a x)
    rw [one_mul]
    exact integral_mono (integrable_section D Q hP x) hi
      fun w => sectionMean_lower (Q w) hz hL hP hp x

/-- A pool of m candidates sharing the auxiliary draw keeps the fraction
m/(m+1) of the averaged positive section mass. -/
theorem Drift.pool (hz : Measurable z) (m : ℕ) :
    Drift D Q z (step D Q m z) ((m:ℝ) / (m+1)) where
  null := fun {S} hS a {x} hx hc => by
    unfold step
    exact integral_eq_zero_of_ae (hc.mono fun w hw => op_null (Q w) m hz hS hx hw)
  lower := fun {L} {P} hL hP a x hp => by
    rw [← integral_const_mul]
    exact integral_mono ((integrable_section D Q hP x).const_mul _)
      (integrable_conditional D Q m hz (measurable_positive hL) (abs_positive L) a x)
      fun w => op_lower (Q w) m hz hL hP hp x

end ParticleReview.Shared
