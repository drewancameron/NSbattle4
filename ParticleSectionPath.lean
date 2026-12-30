module

public import ParticleSectionConcentration
public import ParticleSectionTrim
public import ParticleSectionTotal

/-! # Simultaneous finite-horizon bounds for a bounded mark

At each deterministic radius use one strict count and one strict marked
sum. Together with the unmasked record they control every live mean,
weighted remainder and completed total on the same event.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X]

structure PathGood (π : Measure X) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (n : ℕ) (H A : ℝ) (ζ : DirectNoise X Ω n) : Prop where
  record : RecordGood π z F f n H A ζ
  ordered : ∀ j, PastOrdered z (Slice.past z F j ζ)
  mark : ∀ j ≤ NestedSampling.completed n H,
    RecordGood π z F (fun x => if z x < radius n j then f x else 0) n H A ζ
  count : ∀ j ≤ NestedSampling.completed n H,
    RecordGood π z F (fun x => if z x < radius n j then (1:ℝ) else 0) n H A ζ

variable {π : Measure X} {z f : X → ℝ} {F : ℝ → X → Ω → X} {n j : ℕ}
    {H A : ℝ} {ζ : DirectNoise X Ω n}

theorem PathGood.live (hp : PathGood π z F f n H A ζ) (hz : Measurable z)
    (hu : π.map z = unitDraw) (hb : ∀ x, |f x| ≤ 1) (hj : j ≤ NestedSampling.completed n H) :
    |History.liveMean f n j (directHistory z F n ζ) - inflow π z n j f| ≤
      2 * recordRadius n H A / population n :=
  (hp.ordered j).trim hz hu hb (hp.mark j hj j hj).1 (hp.count j hj j hj).1

theorem PathGood.weighted [IsProbabilityMeasure π] (hp : PathGood π z F f n H A ζ)
    (hz : Measurable z) (hu : π.map z = unitDraw) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hH : 0 ≤ H) (hj : j ≤ NestedSampling.completed n H) :
    |remainingWeight n j * History.liveMean f n j (directHistory z F n ζ) -
      ∫ x in {x | z x < Real.exp (-(j:ℝ) / population n)}, f x ∂π| ≤
        (2 * recordRadius n H A + 2 * H) / population n :=
  (hp.ordered j).weighted_trim hz hu hf hb (hp.mark j hj j hj).1 (hp.count j hj j hj).1 hH hj

theorem PathGood.total (hp : PathGood π z F f n H A ζ) (hz : Measurable z)
    (hu : π.map z = unitDraw) (hb : ∀ x, |f x| ≤ 1) (hj : j ≤ NestedSampling.completed n H) :
    |History.total z f n j (directHistory z F n ζ) - ∫ x, f x ∂π| ≤
      2 * (recordRadius n H A / population n + 2 * recordRadius n H A / population n +
        1 / population n) := by
  have hr := (abs_nonneg _).trans (hp.record j hj).1
  exact total_le_of_record z f F ζ j hb hr (by unfold population; positivity)
    (fun i hi => (hp.record i (hi.trans hj)).1) (fun _ hi => hp.live hz hu hb (hi.trans hj))

variable [MeasurableSpace Ω] [MeasurableSpace W] [IsProbabilityMeasure π]
    {ν : Measure W} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]

theorem SectionRun.path (S : SectionRun π μ ν D Q z F)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) (hA : 0 ≤ A) (n : ℕ) :
    (directLaw π μ n).real {ζ | ¬ PathGood π z F f n H A ζ} ≤
      (2 * H + 3) * (2 + 4 * (H+1)^2) * population n ^ (1-A) := by
  let k := NestedSampling.completed n H
  let B := (2 + 4 * (H+1)^2) * population n ^ (-A)
  let bad (g : X → ℝ) := {ζ | ¬ RecordGood π z F g n H A ζ}
  let mask (j : Fin (k+1)) (g : X → ℝ) := fun x => if z x < radius n j then g x else 0
  let E (j : Fin (k+1)) := bad (mask j f) ∪ bad (mask j 1)
  have hm (j : Fin (k+1)) (g : X → ℝ) (hg : Measurable g) (hg' : ∀ x, |g x| ≤ 1) :
      (directLaw π μ n).real (bad (mask j g)) ≤ B := by
    apply S.concentration _ _ hH hA n
    · exact Measurable.ite (measurableSet_lt S.rank measurable_const) hg measurable_const
    · intro x
      unfold mask
      split <;> simp [hg']
  have he : (directLaw π μ n).real (⋃ j, E j) ≤ (k+1:ℝ) * (2*B) := by
    refine (measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum fun j _ =>
      (measureReal_union_le _ _).trans ((add_le_add (hm j f hf hb)
        (hm j 1 measurable_one (by simp))).trans_eq (two_mul B).symm)).trans_eq ?_)
    simp [nsmul_eq_mul]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans ((add_le_add (S.concentration hf hb hH hA n) he).trans ?_))
  · filter_upwards [S.ordered n] with ξ ho
    intro h
    by_contra hn
    apply h
    refine ⟨by by_contra hc; exact hn (.inl hc),ho,?_,?_⟩
    · intro i hi
      by_contra hc
      exact hn (.inr (mem_iUnion.mpr ⟨⟨i,Nat.lt_succ_of_le hi⟩,.inl hc⟩))
    · intro i hi
      by_contra hc
      exact hn (.inr (mem_iUnion.mpr ⟨⟨i,Nat.lt_succ_of_le hi⟩,.inr hc⟩))
  · have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hk : (k:ℝ) ≤ population n * H := Nat.floor_le (mul_nonneg (by linarith) hH)
    have hb' : 0 ≤ B := by unfold B; positivity
    calc
      B + (k+1:ℝ) * (2*B) = (2*k+3:ℝ)*B := by ring
      _ ≤ ((2*H+3)*population n)*B := mul_le_mul_of_nonneg_right (by linarith) hb'
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add (by linarith : 0 < population n), Real.rpow_one]
        unfold B
        ring

end ParticleReview.Growing
