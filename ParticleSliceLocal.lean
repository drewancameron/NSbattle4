module

public import ParticleSlicePrefix
public import ParticleSliceEscape
public import ParticleSliceHit
public import ParticleSliceTransfer
public import ParticleSliceLaw

/-! # Localisation on a common stream

The comparison only requires pointwise agreement on eligible seeds in
a specified band. The probability bounds are first checked on the
comparison history. No assumptions on the later path enter the transfer.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Slice
open Pool Location

variable {X Ω Λ : Type} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Λ]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Λ} [IsProbabilityMeasure ν]
    {z L : X → ℝ} {F G : ℝ → X → Ω → X} {J : ℝ → X → Λ → X} {δ H c : ℝ}

def Small (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : X → ℝ) (F : ℝ → X → Ω → X)
    (E : ∀ n, Set (History X n)) : Prop :=
  ∀ p : ℕ, Tendsto (fun n => population n ^ p * (directLaw π μ n).real
    (directHistory z F n ⁻¹' E n)) atTop (𝓝 0)

variable {E A : ∀ n, Set (History X n)}

theorem Small.union (he : Small π μ z F E) (ha : Small π μ z F A) :
    Small π μ z F (fun n => E n ∪ A n) := by
  intro p
  have h := (he p).add (ha p)
  rw [add_zero] at h
  refine squeeze_zero (fun _ => mul_nonneg (by unfold population; positivity)
    measureReal_nonneg) (fun n => ?_) h
  rw [← mul_add, Set.preimage_union]
  exact mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (by unfold population; positivity)

theorem Small.same (he : Small π μ z F E) (hm : ∀ n, MeasurableSet (E n))
    (hl : SameLaw π μ ν z F J) : Small π ν z J E :=
  fun p => (he p).congr fun n => congrArg (population n ^ p * ·)
    (congrArg ENNReal.toReal ((hl n).measure_mem_eq (hm n)))

def Match (z : X → ℝ) (F G : ℝ → X → Ω → X) (c : ℝ) : Prop :=
  ∀ a, c ≤ a → a ≤ 1 → ∀ x, z x ≤ a → ∀ e, F a x e = G a x e

omit [MeasurableSpace X] [MeasurableSpace Ω] in
theorem Match.through (h : Match z F G c) {n : ℕ} {ζ : DirectNoise X Ω n}
    (hg : directHistory z F n ζ ∉ escape z c H n) :
    Through (directHistory z F n ζ) (directHistory z G n ζ) (completed n H) := by
  apply direct_prefix
  intro j hj
  exact h _ (le_of_not_gt (fun he => hg ⟨j,hj.le,.inl he⟩))
    (le_of_not_gt fun he => hg ⟨j,hj.le,.inr he⟩)

theorem Match.pass (h : Match z F G c) (hr : Small π μ z F (escape z c H))
    (he : Small π μ z F E)
    (ht : ∀ n (P Q : History X n), Through P Q (completed n H) → Q ∈ E n → P ∈ E n) :
    Small π μ z G E := by
  intro p
  refine squeeze_zero (fun _ => mul_nonneg (by unfold population; positivity)
    measureReal_nonneg) (fun n => mul_le_mul_of_nonneg_left
      (measureReal_mono ?_) (by unfold population; positivity)) (hr.union he p)
  intro ζ hζ
  by_cases hh : directHistory z F n ζ ∈ escape z c H n
  · exact .inl hh
  exact .inr (ht n _ _ (h.through hh) hζ)

theorem Match.escape_small (h : Match z F G c) (hr : Small π μ z F (escape z c H)) :
    Small π μ z G (escape z c H) := by
  refine h.pass hr hr ?_
  rintro n P Q ht ⟨k,hk,he⟩
  refine ⟨k,hk,?_⟩
  rwa [ht k hk]

theorem Match.miss_small (h : Match z F G c) (hr : Small π μ z F (escape z c H))
    (hm : Small π μ z F (missed z L δ H)) : Small π μ z G (missed z L δ H) := by
  refine h.pass hr hm ?_
  rintro n P Q ht hQ ⟨k,hk,hb,hg⟩
  exact hQ ⟨k,hk,hb,by rw [← (ht.mono hb).gap]; exact hg⟩

theorem Match.agreement (h : Match z F G c) (hr : Small π μ z F (escape z c H))
    (hm : Small π μ z F (missed z L δ H)) : Agreement π μ z F G L δ := by
  refine ⟨fun n => directHistory z F n ⁻¹' (escape z c H n ∪ missed z L δ H n),
    by simpa only [pow_one] using hr.union hm 1,fun n ζ he => ?_⟩
  have hg : directHistory z F n ζ ∉ escape z c H n := fun hh => he (.inl hh)
  have hd : directHistory z F n ζ ∉ missed z L δ H n := fun hh => he (.inr hh)
  obtain ⟨k,hk,hb,hh⟩ := not_not.mp hd
  exact ⟨k,hk,hh,(h.through hg).mono hb⟩

end ParticleReview.Slice
