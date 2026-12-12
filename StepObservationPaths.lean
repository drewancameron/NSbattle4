module

public import FiniteJumpMeasurability
public import CutoffFluctuationMoment
public import BorelBirthBracket

/-! # Adding observations on the completed-event grid (Borel path assertion after G5.24)

Represent the step observations by one strict crossing at each completed
event, including H if it is a grid point. This puts deterministic and
random crossings in a single family before applying the vector J1 argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} {ι : Type*} [Fintype ι]

/-- A continuous background with finitely many continuous summands
switched off at measurable times. -/
def finiteJumpExpansion (X : Ω → ClockInterval H → ι → ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (c : Ω → C(ClockInterval H, ι → ℝ))
    (b : κ → Ω → C(ClockInterval H, ι → ℝ)) (u : κ → Ω → ClockInterval H),
    Measurable c ∧ (∀ j, Measurable (b j)) ∧ (∀ j, Measurable (u j)) ∧
    ∀ ω t, X ω t = c ω t + ∑ j, if t < u j ω then b j ω t else 0

namespace finiteJumpExpansion
variable {X Y : Ω → ClockInterval H → ι → ℝ}

theorem add (hX : finiteJumpExpansion X) (hY : finiteJumpExpansion Y) :
    finiteJumpExpansion (X + Y) := by
  obtain ⟨κ, _, c, b, u, hc, hb, hu, hx⟩ := hX
  obtain ⟨β, _, d, e, v, hd, he, hv, hy⟩ := hY
  refine ⟨κ ⊕ β, inferInstance, c + d, Sum.elim b e, Sum.elim u v, hc.add hd,
    Sum.rec hb he, Sum.rec hu hv, ?_⟩
  intro ω t
  simp only [Pi.add_apply, hx, hy, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    ContinuousMap.add_apply]
  exact add_add_add_comm _ _ _ _

omit [Fintype ι] in
theorem cadlag (hX : finiteJumpExpansion X) (ω : Ω) (t : ClockInterval H) :
    ContinuousWithinAt (X ω) (Ici t) t ∧ ∃ y, Tendsto (X ω) (𝓝[<] t) (𝓝 y) := by
  obtain ⟨κ, _, c, b, u, _, _, _, hx⟩ := hX
  let g (i : κ) (s) := if s < u i ω then b i ω s else 0
  have hr (i : κ) : Tendsto (g i) (𝓝[≥] t) (𝓝 (g i t)) := by
    by_cases ht : t < u i ω
    · rw [show g i t = b i ω t from ite_eq_left ht]
      apply (b i ω).continuous.continuousWithinAt.tendsto.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
      exact (ite_eq_left (show s < u i ω from hs)).symm
    · rw [show g i t = 0 from ite_eq_right ht]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_right (not_lt.mpr ((le_of_not_gt ht).trans hs))).symm
  have hl (i : κ) : Tendsto (g i) (𝓝[<] t) (𝓝 (if t ≤ u i ω then b i ω t else 0)) := by
    split
    next ht =>
      apply (b i ω).continuous.continuousWithinAt.tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_left (lt_of_lt_of_le hs ht)).symm
    next ht =>
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge ht))] with s hs
      exact (ite_eq_right (not_lt.mpr (le_of_lt hs))).symm
  rw [funext (hx ω)]
  exact ⟨(c ω).continuous.continuousWithinAt.tendsto.add
    (tendsto_finsetSum Finset.univ fun i _ => hr i), _,
    (c ω).continuous.continuousWithinAt.tendsto.add
      (tendsto_finsetSum Finset.univ fun i _ => hl i)⟩

def path (hX : finiteJumpExpansion X) (ω : Ω) : DPath H (ι) where
  val := X ω
  rightContinuous t := (hX.cadlag ω t).1
  leftLimit t := (hX.cadlag ω t).2

theorem measurable_path (hX : finiteJumpExpansion X) (hH : 0 ≤ H) : Measurable hX.path := by
  obtain ⟨κ, _, c, b, u, hc, hb, hu, hx⟩ := id hX
  exact measurable_finiteJumpPath hH hX.path c b u hc hb hu hx

end finiteJumpExpansion

/-- A grid path with arbitrary measurable vector values, after subtracting
a continuous centering path. At the final time all strict summands vanish. -/
theorem finiteJumpExpansion_completed (n : ℕ) (hH : 0 ≤ H)
    (z : ℕ → Ω → ι → ℝ) (hz : ∀ k, Measurable (z k))
    (p : C(ClockInterval H, ι → ℝ)) :
    finiteJumpExpansion (fun ω (t : ClockInterval H) => z (completed n t) ω - p t) := by
  let J := completed n H
  have hp : 0 < population n := by unfold population; positivity
  let u (i : Fin J) : ClockInterval H :=
    ⟨((i.val + 1 : ℕ) : ℝ) / population n, div_nonneg (Nat.cast_nonneg _) hp.le,
      (div_le_iff₀ hp).mpr (by
        rw [mul_comm]
        exact (Nat.le_floor_iff (mul_nonneg hp.le hH)).mp i.isLt)⟩
  let C : (ι → ℝ) → C(ClockInterval H, ι → ℝ) := ContinuousMap.const _
  have hC : Measurable C := ContinuousMap.continuous_const'.measurable
  refine ⟨Fin J, inferInstance, fun ω => C (z J ω) - p,
    fun i ω => C (z i ω - z (i.val + 1) ω), fun i _ => u i,
    (hC.comp (hz J)).sub_const _, fun i => hC.comp ((hz _).sub (hz _)),
    fun _ => measurable_const, ?_⟩
  intro ω t
  let k := completed n t
  have hk : k ≤ J := Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 hp.le)
  have ht (i : Fin J) : t < u i ↔ k ≤ i.val := by
    rw [← Nat.lt_succ_iff]
    change (t : ℝ) < ((i.val + 1 : ℕ) : ℝ) / population n ↔ k < i.val + 1
    rw [lt_div_iff₀ hp, mul_comm]
    exact (Nat.floor_lt (mul_nonneg hp.le t.2.1)).symm
  change z k ω - p t = z J ω - p t +
    ∑ i : Fin J, if t < u i then z i ω - z (i.val + 1) ω else 0
  simp only [ht]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => if k ≤ i then z i ω - z (i + 1) ω else 0),
    ← Finset.sum_filter, ← Finset.sum_range_sub_sum_range hk,
    Finset.sum_range_sub' (fun i => z i ω), Finset.sum_range_sub' (fun i => z i ω)]
  abel

variable {d m l : ℕ}

/-- Completed-event coordinates of the challenge vector with zeros in
the interpolated record and moving cut slots. -/
def stepFluctuation (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) : Coord m l → ℝ
  | .record _ | .cut _ => 0
  | c => fluctuation M F n ω t c

private def stepValue (M : Model d) (F : Tests M m l) (n k : ℕ)
    (ω : Noise M.toSamplerData n) : Coord m l → ℝ
  | .record _ | .cut _ => 0
  | .current => currentMass M n ω k
  | .revealed => revealedMass M n ω k
  | .currentClock => -Real.log (currentMass M n ω k)
  | .revealedClock => -Real.log (revealedMass M n ω k)
  | .live i => liveMean M.toSamplerData n ω k (F.base i)
  | .evidence => total M.toSamplerData n ω k

private def stepCentre (M : Model d) (F : Tests M m l) (t : ℝ) : Coord m l → ℝ
  | .record _ | .cut _ => 0
  | c => centre M F t c

private theorem measurable_stepValue (M : Model d) (F : Tests M m l) (n k : ℕ)
    (c : Coord m l) : Measurable fun ω => stepValue M F n k ω c := by
  have hr : Measurable fun ω => revealedMass M n ω k := by
    by_cases hk : k = 0
    · simp only [revealedMass, hk, ite_true]
      exact measurable_const
    · simp only [revealedMass, hk, ite_false]
      exact M.measurable_mass.comp (measurable_deleted M.toSamplerData n k)
  cases c with
  | record | cut => exact measurable_const
  | current => exact measurable_currentMass M n k
  | revealed => exact hr
  | currentClock => exact (measurable_currentMass M n k).log.neg
  | revealedClock => exact hr.log.neg
  | live i => exact measurable_liveMean _ n k (F.continuous_base i).measurable
  | evidence => exact measurable_total _ n k

private theorem continuous_stepCentre (M : Model d) (F : Tests M m l)
    (c : Coord m l) : Continuous fun t => stepCentre M F t c := by
  cases c with
  | record | cut | evidence => exact continuous_const
  | current | revealed => exact Real.continuous_exp.comp continuous_id.neg
  | currentClock | revealedClock => exact continuous_id
  | live i =>
    obtain ⟨_, hB⟩ := F.bounded_base i
    exact continuous_fluidLiveMean_borel M (F.continuous_base i).measurable hB

/-- Both mass cutoffs, logarithmic clocks, live averages and total
evidence in their actual completed-event convention, jointly. -/
theorem finiteJumpExpansion_stepFluctuation (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : ι → Coord m l) (n : ℕ) :
    finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) j =>
      stepFluctuation M F n ω t (i j)) := by
  let z := fun k ω j => Real.sqrt (population n) * stepValue M F n k ω (i j)
  let p : C(ClockInterval H, ι → ℝ) :=
    ⟨fun t j => Real.sqrt (population n) * stepCentre M F t (i j),
      continuous_pi fun j => continuous_const.mul
        ((continuous_stepCentre M F (i j)).comp continuous_subtype_val)⟩
  have hz (k) : Measurable (z k) := Measurable.of_eval fun j =>
    (measurable_stepValue M F n k (i j)).const_mul _
  convert finiteJumpExpansion_completed n hH z hz p using 1
  funext ω t j
  change stepFluctuation M F n ω t (i j) =
    Real.sqrt (population n) * stepValue M F n (completed n t) ω (i j) -
    Real.sqrt (population n) * stepCentre M F t (i j)
  cases i j <;> simp [stepFluctuation, stepValue, stepCentre, fluctuation, observation, mul_sub]

end NestedSampling
