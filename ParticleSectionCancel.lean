module

public import ParticleSectionFlat
public import ParticleSectionRoot
public import ParticleSectionTrim
public import ParticleSectionDiscount
public import ParticleSectionTotal

/-! # Cancellation of the common strict-cut drift

The prediction and live sum have the same constant-density term at the
realised cut. Their difference therefore retains only the two centred
record tests, the shell error and a quadratic remainder.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing
open Pool Menu Location

variable {X W Ω : Type} {n j : ℕ} {z f : X → ℝ} {F : ℝ → X → Ω → X}
    {ζ : DirectNoise X Ω n} {H B M : ℝ}

/-- At the actual maximum all live labels outside the strict mask are
ties. The shell count includes the victim and may include prior deaths. -/
theorem PastOrdered.live_shell {t : Slice.Past X n j} (ho : PastOrdered z t)
    (o : OrderCode n) (hb : ∀ x, |f x| ≤ 1) :
    |(∑ i, f (t.2 i)) -
      recordSum z (fun x => if z x < cut z t.2 o then f x else 0) t| ≤
        recordSum z ({x | z x = cut z t.2 o}.indicator 1) t := by
  let a := cut z t.2 o
  let g := {x | z x = a}.indicator (1 : X → ℝ)
  have hp (x) : 0 ≤ g x := indicator_nonneg (fun _ _ => zero_le_one) _
  have hd : (∑ i : Fin j, if z ((t.1 i).1 (victimRank z (t.1 i).1 (t.1 i).2.1)) < a
      then f ((t.1 i).1 (victimRank z (t.1 i).1 (t.1 i).2.1)) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (not_lt_of_ge (ho o i))
  refine le_trans ?_ (show (∑ i, g (t.2 i)) ≤ recordSum z g t from
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hp _))
  unfold recordSum
  rw [hd,add_zero,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  dsimp only [g]
  rcases (Slice.le_cut z t.2 o i).lt_or_eq with h|h
  · rw [ite_eq_left h,sub_self,abs_zero]
    exact hp _
  · rw [ite_eq_right h.not_lt,sub_zero,indicator_of_mem (show t.2 i ∈ {x | z x = a} from h)]
    exact hb _

variable [MeasurableSpace X] [MeasurableSpace W]

def sectionDeviation (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z f : X → ℝ) {n j : ℕ} (a : ℝ)
    (t : Slice.Past X n j) :=
  (recordSum z (maskedStep D Q z a f) t - fluid π z n j (maskedStep D Q z a f)) -
    (recordSum z (fun x => if z x < a then f x else 0) t -
      fluid π z n j (fun x => if z x < a then f x else 0))

def discountDeviation (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (j : ℕ) (ζ : DirectNoise X Ω n) :=
  (∑ i ∈ Finset.range j, remainingWeight n (i+1) / population n *
    sectionDeviation π D Q z f (cut z (Slice.past z F i ζ).2 (ζ.2 i).1)
      (Slice.past z F i ζ)) / Real.sqrt (population n)

private theorem cancel_bound {N p m u v U V I E : ℝ}
    (hp : |N * p - u| ≤ 1 + B) (hm : |N * m - v| ≤ B)
    (hu : |U - I| ≤ E) (hv : |V - I| ≤ E) :
    |N * (p - m) - ((u - U) - (v - V))| ≤ 1 + 2 * B + 2 * E := by
  rw [abs_le] at hp hm hu hv ⊢
  constructor <;> linarith

variable [MeasurableSpace Ω] {π : Measure X} [IsProbabilityMeasure π]
    {ν : Measure W} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem cancel (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (ho : PastOrdered z (Slice.past z F j ζ)) (hg : MeshGood D Q z (Slice.past z F j ζ) B)
    (o : OrderCode n) (ha : cut z (Slice.past z F j ζ).2 o ∈ Icc (0:ℝ) 1)
    (hj : j / population n ≤ H) :
    |population n * (directPrediction μ z F f (Slice.past z F j ζ).2 -
      History.liveMean f n j (directHistory z F n ζ)) -
      sectionDeviation π D Q z f (cut z (Slice.past z F j ζ).2 o) (Slice.past z F j ζ)| ≤
      1 + 2 * B + 2 * population n * Real.exp (2 * H) *
        |cut z (Slice.past z F j ζ).2 o - radius n j| ^ 2 := by
  have hs := hg.2 (cut z (Slice.past z F j ζ).2 o)
  have hp := (ho.prediction_error S.rank S.draw S.law hf hb o).trans (add_le_add le_rfl hs)
  have hm := (ho.live_shell o hb).trans hs
  have hn : 0 < (n : ℝ) + 2 := by positivity
  have he : population n * History.liveMean f n j (directHistory z F n ζ) =
      ∑ i, f ((Slice.past z F j ζ).2 i) := by
    rw [History.liveMean, population, mul_div_cancel₀ _ hn.ne']
    rfl
  rw [← he] at hm
  rw [mul_assoc 2 (population n),mul_assoc 2]
  exact cancel_bound hp hm (fluid_maskedStep_flat S.joint S.rank S.uniform hf hb ha hj)
    (fluid_flat S.rank S.uniform hf hb ha hj)

end SectionRun

/-- The sum of all post-event volumes divided by N is at most one. -/
theorem discount_compare {u v : ℕ → ℝ} (hB : 0 ≤ B)
    (h : ∀ i < j, |population n * u i - v i| ≤ B) :
    |(∑ i ∈ Finset.range j, remainingWeight n (i+1) * u i) / Real.sqrt (population n) -
      (∑ i ∈ Finset.range j, remainingWeight n (i+1) / population n * v i) /
        Real.sqrt (population n)| ≤ B / Real.sqrt (population n) := by
  have hn : 0 < population n := by unfold population; positivity
  rw [← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans ?_) (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ i ∈ Finset.range j, eventWeight n (i+1) * B := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hw : 0 < remainingWeight n (i+1) := Real.exp_pos _
      rw [show remainingWeight n (i+1) * u i - remainingWeight n (i+1) / population n * v i =
        remainingWeight n (i+1) / population n * (population n * u i - v i) by field_simp,
        abs_mul, abs_of_pos (div_pos hw hn)]
      exact mul_le_mul (sub_nonneg.mp (eventWeight_correction n i).1)
        (h i (Finset.mem_range.mp hi)) (abs_nonneg _) (eventWeight_succ_pos _ _).le
    _ ≤ _ := by
      rw [← Finset.sum_mul,sum_eventWeight]
      exact mul_le_of_le_one_left hB (sub_le_self _ (Real.exp_pos _).le)

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem cancel_discount (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H)
    (ho : ∀ i, PastOrdered z (Slice.past z F i ζ))
    (ha : ∀ i o, cut z (Slice.past z F i ζ).2 o ∈ Icc (0:ℝ) 1)
    (hg : ∀ i ≤ NestedSampling.completed n H, MeshGood D Q z (Slice.past z F i ζ) B)
    (hr : RootGood π z F f n H M ζ) (hj : j ≤ NestedSampling.completed n H) :
    |discountDrift μ z F f j ζ - discountDeviation π D Q z F f j ζ| ≤
      (1 + 2 * B + 2 * Real.exp (2 * H) * (3 * M + 1)^2 / population n) /
        Real.sqrt (population n) := by
  have hn : 0 < population n := by unfold population; positivity
  have hB : 0 ≤ B := by
    refine le_trans ?_ ((hg 0 (Nat.zero_le _)).2 0)
    unfold recordSum
    exact add_nonneg (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
      (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
  unfold discountDrift discountDeviation
  refine discount_compare (by positivity) (fun i hi => ?_)
  have hi' := hi.le.trans hj
  let o := (ζ.2 i).1
  refine (S.cancel hf hb (ho i) (hg i hi') o (ha i o) (event_time_le hH hi')).trans
    (add_le_add le_rfl ?_)
  have he := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hn.le) ((hr i hi').2 o) 2
  rw [le_div_iff₀ hn]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ 2 * Real.exp (2 * H)))

end SectionRun
end ParticleReview.Growing
