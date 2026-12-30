module

public import ParticleGrowingCoupling
public import ParticleGrowingTransfer
public import ParticleSliceInference

/-! # From a horizon coupling to stopped laws for a triangular array -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X U : Type} {Ω Λ : ℕ → Type} [MeasurableSpace X] [MeasurableSpace U]
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Λ n)]
    {π : Measure X} [IsProbabilityMeasure π] {ρ : Measure U} [IsProbabilityMeasure ρ]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : ∀ n, Measure (Λ n)} [∀ n, IsProbabilityMeasure (ν n)]
    {z L : X → ℝ} {J : ℝ → X → U → X}
    {F G : ∀ n, ℝ → X → Ω n → X} {P : ∀ n, ℝ → X → Λ n → X}
    {moments : Bool} {δ H : ℝ}

/-- One crossing for the reference and the array. The variances are shared
by the two algorithms for each fixed mark and both types of search. -/
def Comparison (moments : Bool) (π : Measure X) [IsProbabilityMeasure π]
    (ρ : Measure U) [IsProbabilityMeasure ρ] (ν : ∀ n, Measure (Λ n))
    [∀ n, IsProbabilityMeasure (ν n)] (z L : X → ℝ)
    (J : ℝ → X → U → X) (P : ∀ n, ℝ → X → Λ n → X) : Prop :=
  ∀ {δ : ℝ}, 0 < δ → ∃ t,
    DirectStop π ρ z J L δ t ∧ RowStop π ν z P L δ t ∧
    ∀ {u : X → ℝ}, Measurable u → (∃ B : ℝ, ∀ x, |u x| ≤ B) →
      ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧
        DirectReports π ρ z J L u δ t (∫ x, u x ∂π)
          ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W ∧
        Reports moments π ν z P L u δ t (∫ x, u x ∂π)
          ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W

/-- Sufficient growth for weak convergence (false) and for
convergence of the actual scaled moments as well (true). -/
def Fast (moments : Bool) (m : ℕ → ℕ) : Prop :=
  Tendsto (fun n => population n ^ (moments.toNat + 1) / ((m n : ℝ) + 1)) atTop (𝓝 0)

theorem compare_of_agree (hz : Measurable z) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hj : Slice.Inference π ρ z J L)
    (hF : ∀ n, Measurable (fun s : ℝ × X × Ω n => F n s.1 s.2.1 s.2.2))
    (hG : ∀ n, Measurable (fun s : ℝ × X × Ω n => G n s.1 s.2.1 s.2.2))
    (hP : ∀ n, Measurable (fun s : ℝ × X × Λ n => P n s.1 s.2.1 s.2.2))
    (he : SameLaw π (fun _ => ρ) μ z (fun _ => J) F)
    (hp : SameLaw π μ ν z G P)
    (ha : ∀ {δ : ℝ}, 0 < δ → Agree moments π μ z F G L δ) :
    Comparison moments π ρ ν z L J P := by
  intro δ hδ
  obtain ⟨t,hs,hr⟩ := hj.stopped hδ
  have ag := ha hδ
  have aw : WeakAgreement π μ z F G L δ := by
    cases moments
    · exact ag
    · exact Agreement.weak ag
  have stop := aw.stop hz hL hG (he.stop hz hL hF (ofDirectStop hs))
  refine ⟨t,hs,hp.stop hz hL hP stop,fun {u} hu bu => ?_⟩
  obtain ⟨V,W,hV,hW,hd⟩ := hr hu bu
  refine ⟨V,W,hV,hW,hd,hp.transfer hz hL hP hu
    (ag.transfer hz hL hG hu (fun _ => ⟨h0,bu⟩) ?_)⟩
  have ref := he.reports hz hL hF hu (ofDirectReports hd)
  cases moments
  · exact ref.weak
  · exact ref

theorem agree_of_horizon (hz : Measurable z) (hL : Measurable L)
    (he : SameLaw π (fun _ => ρ) μ z (fun _ => J) F)
    (hm : Slice.Small π ρ z J (Slice.missed z L δ H))
    (hd : Tendsto (fun n => population n ^ moments.toNat *
      (directLaw π (μ n) n).real {ζ | ¬ Slice.Through (directHistory z (F n) n ζ)
        (directHistory z (G n) n ζ) (completed n H)}) atTop (𝓝 0)) :
    Agree moments π μ z F G L δ := by
  let E n := directHistory z (F n) n ⁻¹' Slice.missed z L δ H n
  let A n := {ζ | ¬ Slice.Through (directHistory z (F n) n ζ)
      (directHistory z (G n) n ζ) (completed n H)}
  have hr : Tendsto (fun n => population n ^ moments.toNat *
      (directLaw π (μ n) n).real (E n)) atTop (𝓝 0) :=
    (hm moments.toNat).congr fun n => congrArg (population n ^ moments.toNat * ·)
      (congrArg ENNReal.toReal ((he n).measure_mem_eq (Slice.measurableSet_missed hz hL δ H n)))
  refine ⟨fun n => E n ∪ A n,?_,fun n ζ hζ => ?_⟩
  · have ht := hr.add hd
    rw [zero_add] at ht
    have h : Tendsto (fun n => population n ^ moments.toNat *
        (directLaw π (μ n) n).real (E n ∪ A n)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => mul_nonneg (by unfold population; positivity)
        measureReal_nonneg) (fun n => ?_) ht
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (by unfold population; positivity)
    cases moments <;> simpa using h
  · have h1 : directHistory z (F n) n ζ ∉ Slice.missed z L δ H n := fun h => hζ (.inl h)
    obtain ⟨k,hk,hl,hg⟩ := not_not.mp h1
    have h2 : Slice.Through (directHistory z (F n) n ζ) (directHistory z (G n) n ζ)
        (completed n H) := by_contra fun h => hζ (.inr h)
    exact ⟨k,hk,hg,h2.mono hl⟩

variable [MeasurableEq X] {m : ℕ → ℕ}

theorem compare_of_rate (hz : Measurable z) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hj : Slice.Inference π ρ z J L)
    (hF : ∀ n, Measurable (fun s : ℝ × X × Ω n => F n s.1 s.2.1 s.2.2))
    (hG : ∀ n, Measurable (fun s : ℝ × X × Ω n => G n s.1 s.2.1 s.2.2))
    (hP : ∀ n, Measurable (fun s : ℝ × X × Λ n => P n s.1 s.2.1 s.2.2))
    (he : SameLaw π (fun _ => ρ) μ z (fun _ => J) F)
    (hp : SameLaw π μ ν z G P) (hm : Fast moments m)
    (cost : ∀ c : ℝ, 0 < c → c ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n a, c ≤ a → a ≤ 1 → ∀ x,
        (μ n).real {ω | F n a x ω ≠ G n a x ω} ≤ C / ((m n : ℝ) + 1)) :
    Comparison moments π ρ ν z L J P := by
  refine compare_of_agree hz hL h0 hj hF hG hP he hp fun {δ} hδ => ?_
  obtain ⟨t,hs,all⟩ := hj.comparison hδ
  let H := t + 1
  have hH : 0 ≤ H := (hs.positive.trans (lt_add_one t)).le
  have hH' : t < H := lt_add_one _
  let c := r H / 2
  have hc : 0 < c := half_pos (Real.exp_pos _)
  have hc' : c < r H := half_lt_self (Real.exp_pos _)
  have hc1 : c ≤ 1 := hc'.le.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hH))
  obtain ⟨C,hC,hcost⟩ := cost c hc hc1
  refine agree_of_horizon hz hL he (all hH').1 ?_
  have ht := (hj.escape hH hc hc' moments.toNat).add (Tendsto.mul_const (H*C) hm)
  rw [zero_mul, add_zero] at ht
  refine squeeze_zero (fun n => mul_nonneg (by unfold population; positivity)
    measureReal_nonneg) (fun n => ?_) ht
  have hb := disagreement_le π (μ n) hz (hF n) (hG n) n H (p := C / ((m n : ℝ) + 1))
    (by positivity) (hcost n)
  unfold Measure.real at hb
  rw [← (he n).measure_mem_eq (Slice.measurableSet_escape hz c H n)] at hb
  have hN : 0 ≤ population n := by unfold population; positivity
  apply (mul_le_mul_of_nonneg_left hb (pow_nonneg hN moments.toNat)).trans
  rw [mul_add]
  refine add_le_add le_rfl ?_
  have hfloor : (completed n H : ℝ) ≤ population n * H := Nat.floor_le (mul_nonneg hN hH)
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hfloor (div_nonneg hC (by positivity : 0 ≤ (m n : ℝ) + 1)))
    (pow_nonneg hN moments.toNat)).trans_eq
  rw [pow_succ]
  ring

end ParticleReview.Growing
