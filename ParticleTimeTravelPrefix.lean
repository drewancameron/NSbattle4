module

public import ParticleTimeTravelPrefixExp

/-! # Simultaneous epoch counts and travel distances

The three one-step estimates are conditional on a measurable history
at the start of a surviving epoch. The conclusion applies to every
surviving prefix on a single event, including prefixes chosen later
using the entire trajectory.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
namespace ParticleReview.Shrinking
variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m)

/-- Conditional bounds at epoch boundaries. The exceptional start is
known at the left boundary, while a failed ordinary epoch and its travel
are observed by the right boundary. Only the lower bound on good counts
is needed, so the indicators need not be specified off surviving paths. -/
structure TravelPrefixInputs (K : Ω → ℕ) (l : ℕ) (good D : ℕ → Ω → ℝ) (R γ : ℝ) where
  exceptional : ℕ → Set Ω
  failed : ℕ → Set Ω
  survival_measurable : ∀ i, MeasurableSet[F i] {ω | l*i < K ω}
  exceptional_measurable : ∀ i, MeasurableSet[F i] (exceptional i)
  failed_measurable : ∀ i, MeasurableSet[F (i+1)] (failed i)
  travel_measurable : ∀ i, Measurable[F (i+1)] (D i)
  travel_integrable : ∀ i, Integrable (fun ω => exp (D i ω)) P
  cover : ∀ i ω, l*(i+1) < K ω →
    1 ≤ good i ω + (exceptional i).indicator (fun _ => (1:ℝ)) ω +
      (failed i).indicator (fun _ => (1:ℝ)) ω
  survival : ∀ (i : ℕ) (A : Set Ω), MeasurableSet[F i] A → A ⊆ {ω | l*i < K ω} →
    P.real (A ∩ exceptional i ∩ {ω | l*(i+1) < K ω}) ≤ (1-γ) * P.real (A ∩ exceptional i)
  failure : ∀ (i : ℕ) (A : Set Ω), MeasurableSet[F i] A → A ⊆ {ω | l*i < K ω} →
    (exp 1-1) * P.real (A ∩ failed i) ≤ (exp (1/4)-1) * P.real A
  travel : ∀ (i : ℕ) (A : Set Ω), MeasurableSet[F i] A → A ⊆ {ω | l*i < K ω} →
    (∫ ω in A, exp (D i ω) ∂P) ≤ exp R * P.real A

private theorem prefix_bernoulli (A B : Set Ω) (hB : MeasurableSet B) (b : ℝ) :
    Integrable (fun ω => exp (b * B.indicator (fun _ => (1:ℝ)) ω)) P ∧
    (∫ ω in A, exp (b * B.indicator (fun _ => (1:ℝ)) ω) ∂P) =
      P.real (A ∩ B) * exp b + P.real (A \ B) := by
  have he : (fun ω => exp (b * B.indicator (fun _ => (1:ℝ)) ω)) =
      fun ω => B.indicator (fun _ => exp b) ω + Bᶜ.indicator (fun _ => (1:ℝ)) ω := by
    ext ω
    by_cases h : ω ∈ B <;> simp [h]
  have hi := (integrable_const (μ := P) (exp b)).indicator hB
  have hj := (integrable_const (μ := P) (1:ℝ)).indicator hB.compl
  rw [he]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi.restrict hj.restrict,setIntegral_indicator hB,setIntegral_indicator hB.compl,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one]
  rfl

private theorem prefix_centered (S : ℕ → Set Ω) (hS : Antitone S)
    (hm : ∀ i, MeasurableSet[F i] (S i)) (X : ℕ → Ω → ℝ) (b : ℝ)
    (hx : ∀ i, Measurable[F (i+1)] (X i))
    (hi : ∀ i, Integrable (fun ω => exp (X i ω)) P)
    (he : ∀ (i : ℕ) (A : Set Ω), MeasurableSet[F i] A → A ⊆ S i →
      (∫ ω in A, exp (X i ω) ∂P) ≤ exp b * P.real A)
    (h : ℝ) :
    ∃ A : Set Ω, MeasurableSet A ∧ P.real A ≤ exp (-h) ∧
      ∀ ω ∉ A, ∀ j : ℕ, ω ∈ S j → (∑ i ∈ Finset.range j, X i ω) ≤ b*j + h := by
  have hy (i) : Integrable (fun ω => exp (X i ω - b)) P := by
    simp only [exp_sub]
    exact (hi i).div_const _
  have hz (i) (A : Set Ω) (hA : MeasurableSet[F i] A) (hs : A ⊆ S i) :
      (∫ ω in A ∩ S (i+1), exp (X i ω - b) ∂P) ≤ P.real A := by
    refine (setIntegral_mono_set (hy i).integrableOn (ae_of_all _ fun _ => (exp_pos _).le)
      (show A ∩ S (i+1) ⊆ A from inter_subset_left).eventuallySubset).trans ?_
    simp only [exp_sub]
    rw [integral_div,div_le_iff₀' (exp_pos _)]
    exact he i A hA hs
  obtain ⟨A,hm',hp,ha⟩ := time_travel_prefix_exp P F S hS hm (fun i ω => X i ω - b)
    (fun i => (hx i).sub_const _) hy hz h
  refine ⟨A,hm',hp,fun ω hw j hj => ?_⟩
  have hsum := ha ω hw j hj
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  linarith only [hsum]

/-- All prefixes ending strictly before the hit obey both bounds.
The three crossing probabilities are each at most exp(-h). -/
theorem time_travel_prefix (K : Ω → ℕ) (l : ℕ) (good D : ℕ → Ω → ℝ) (R γ : ℝ)
    (hγ : 0 < γ) (H : TravelPrefixInputs P F K l good D R γ) (h : ℝ) (_hh : 0 < h) :
    ∃ A : Set Ω, MeasurableSet A ∧ P.real A ≤ 3 * exp (-h) ∧
      ∀ ω ∉ A, ∀ j : ℕ, l*j < K ω →
        (3/4:ℝ) * j - h*(1+γ⁻¹) ≤ (∑ i ∈ Finset.range j, good i ω) ∧
        (∑ i ∈ Finset.range j, D i ω) ≤ R*j+h := by
  let S := fun i => {ω | l*i < K ω}
  let I := fun i => (H.exceptional i).indicator (fun _ => (1:ℝ))
  let U := fun i => (H.failed i).indicator (fun _ => (1:ℝ))
  have hS : Antitone S := fun _ _ hij _ hw => lt_of_le_of_lt (Nat.mul_le_mul_left _ hij) hw
  have hI (i) : Measurable[F (i+1)] (I i) :=
    (measurable_const.indicator (H.exceptional_measurable i)).mono (F.mono (Nat.le_succ i)) le_rfl
  have hU (i) : Measurable[F (i+1)] (U i) :=
    measurable_const.indicator (H.failed_measurable i)
  have hsurv (i) (A : Set Ω) (hA : MeasurableSet[F i] A) (hs : A ⊆ S i) :
      (∫ ω in A ∩ S (i+1), exp (γ * I i ω) ∂P) ≤ P.real A := by
    have hm := F.le i _ (H.exceptional_measurable i)
    have hp : (1-γ) * exp γ ≤ 1 := by
      have hl : 1-γ ≤ exp (-γ) := by linarith only [add_one_le_exp (-γ)]
      refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans_eq ?_
      rw [← exp_add,neg_add_cancel,exp_zero]
    unfold I
    rw [(prefix_bernoulli P _ _ hm γ).2,inter_right_comm]
    refine (add_le_add (mul_le_mul_of_nonneg_right (H.survival i A hA hs) (exp_pos _).le)
      (measureReal_mono (sdiff_subset_sdiff_left inter_subset_left))).trans ?_
    rw [mul_right_comm]
    exact (add_le_add_left (mul_le_of_le_one_left measureReal_nonneg hp) _).trans_eq
      (measureReal_inter_add_sdiff hm)
  have hfail (i) (A : Set Ω) (hA : MeasurableSet[F i] A) (hs : A ⊆ S i) :
      (∫ ω in A, exp (U i ω) ∂P) ≤ exp (1/4) * P.real A := by
    have hm := F.le _ _ (H.failed_measurable i)
    have he := (prefix_bernoulli P A _ hm 1).2
    simp only [one_mul] at he
    unfold U
    rw [he]
    linarith only [H.failure i A hA hs,measureReal_inter_add_sdiff (μ := P) (s := A) hm]
  obtain ⟨A,hA,ha,ha'⟩ := time_travel_prefix_exp P F S hS H.survival_measurable
    (fun i ω => γ * I i ω) (fun i => (hI i).const_mul _)
    (fun i => (prefix_bernoulli P univ _ (F.le _ _ (H.exceptional_measurable i)) γ).1) hsurv h
  obtain ⟨B,hB,hb,hb'⟩ := prefix_centered P F S hS H.survival_measurable U (1/4) hU
    (fun i => by simpa only [one_mul] using
      (prefix_bernoulli P univ _ (F.le _ _ (H.failed_measurable i)) 1).1) hfail h
  obtain ⟨C,hC,hc,hc'⟩ := prefix_centered P F S hS H.survival_measurable D R
    H.travel_measurable H.travel_integrable H.travel h
  refine ⟨A ∪ B ∪ C,(hA.union hB).union hC,?_,?_⟩
  · exact (measureReal_union_le ..).trans ((add_le_add
      ((measureReal_union_le ..).trans (add_le_add ha hb)) hc).trans_eq (by ring))
  intro ω hw j hj
  refine ⟨?_,hc' ω (fun h => hw (Or.inr h)) j hj⟩
  have hi := ha' ω (fun h => hw (Or.inl (Or.inl h))) j hj
  have hu := hb' ω (fun h => hw (Or.inl (Or.inr h))) j hj
  rw [← Finset.mul_sum] at hi
  have hI' := (le_div_iff₀' hγ).mpr hi
  rw [div_eq_mul_inv] at hI'
  have he : (∑ _i ∈ Finset.range j, (1:ℝ)) ≤
      ∑ i ∈ Finset.range j, (good i ω + I i ω + U i ω) := by
    refine Finset.sum_le_sum fun i hit => H.cover i ω ?_
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Finset.mem_range.mp hit))) hj
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    Finset.sum_add_distrib] at he
  linarith only [he,hI',hu]

end ParticleReview.Shrinking
