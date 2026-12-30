module

public import ParticleSectionInnovation
public import ParticleSectionInitial
public import ParticleSectionLinearity
public import ParticleSectionFluid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import all BackwardNoiseEquation

/-! # Backward substitution for the centred direct record

Integrate a bounded family of deterministic tests against the completed
record. The initial labels enter at zero. Each birth and the matching
deterministic inflow enter at that birth's completion time. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Growing
open Pool

variable {X Ω : Type} [MeasurableSpace X] {n : ℕ} {C h : ℝ} {B : ℝ → X → ℝ}

def sectionPrimitive (B : ℝ → X → ℝ) (h s : ℝ) (x : X) := ∫ u in s..h, B u x

omit [MeasurableSpace X] in
private theorem record_birth_sum (z f : X → ℝ) (F : ℝ → X → Ω → X)
    (ζ : DirectNoise X Ω n) (k : ℕ) :
    recordSum z f (Slice.past z F k ζ) =
      recordSum z f (Slice.past z F 0 ζ) + ∑ i ∈ Finset.range k, f (eventBirth z F n i ζ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [recordSum_succ,ih,Finset.sum_range_succ,add_assoc]

private theorem test_integrable (hB : Measurable (Function.uncurry B))
    (hb : ∀ s x, |B s x| ≤ C) {a : ℝ} (ha : a ≤ h) (x : X) :
    IntervalIntegrable (fun s => B s x) volume a h := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
  exact Integrable.of_bound hB.of_uncurry_right.aestronglyMeasurable C (ae_of_all _ fun s => hb s x)

/-- Integrate a bounded time-dependent mark before or after a finite measure. -/
theorem sectionPrimitive_integral (π : Measure X) [IsFiniteMeasure π]
    (hB : Measurable (Function.uncurry B)) (hb : ∀ s x, |B s x| ≤ C)
    {a : ℝ} (ha : a ≤ h) :
    IntervalIntegrable (fun s => ∫ x, B s x ∂π) volume a h ∧
      (∫ s in a..h, ∫ x, B s x ∂π) = ∫ x, sectionPrimitive B h a x ∂π := by
  have hi : Integrable (Function.uncurry B) ((volume.restrict (Ioc a h)).prod π) :=
    .of_bound hB.aestronglyMeasurable C (ae_of_all _ fun p => hb p.1 p.2)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
  simp only [sectionPrimitive,intervalIntegral.integral_of_le ha]
  exact ⟨hi.integral_prod_left,integral_integral_swap hi⟩

private theorem integrate_initial (π : Measure X) [IsFiniteMeasure π] (z : X → ℝ)
    (F : ℝ → X → Ω → X) (hB : Measurable (Function.uncurry B))
    (hb : ∀ s x, |B s x| ≤ C) (hh : 0 ≤ h) (ζ : DirectNoise X Ω n) :
    let J (f : X → ℝ) := recordSum z f (Slice.past z F 0 ζ) - population n * ∫ x, f x ∂π
    IntervalIntegrable (fun s => J (B s)) volume 0 h ∧
      (∫ s in 0..h, J (B s)) = J (sectionPrimitive B h 0) := by
  intro J
  obtain ⟨hi,he⟩ := sectionPrimitive_integral π hB hb hh
  let u (i : Label n) (s : ℝ) := B s (ζ.1 i)
  have hu (i : Label n) : IntervalIntegrable (u i) volume 0 h :=
    test_integrable hB hb hh _
  have hs : IntervalIntegrable (fun s => ∑ i, u i s) volume 0 h := by
    rw [show (fun s => ∑ i, u i s) = ∑ i, u i by ext; simp]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => hu i)
  simp only [J,recordSum,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  refine ⟨hs.sub (hi.const_mul (population n)),?_⟩
  change (∫ s in 0..h, (∑ i, u i s) - population n * (∫ x, B s x ∂π)) =
    (∑ i, sectionPrimitive B h 0 (ζ.1 i)) - population n * (∫ x, sectionPrimitive B h 0 x ∂π)
  rw [intervalIntegral.integral_sub hs (hi.const_mul _),intervalIntegral.integral_const_mul,
    he,intervalIntegral.integral_finsetSum (fun i _ => hu i)]
  rfl

/-- The deterministic backward identity on every labelled stream. The right
endpoint of each completed cell is the lower limit of its primitive. -/
theorem section_backward (π : Measure X) [IsFiniteMeasure π] (z : X → ℝ)
    (F : ℝ → X → Ω → X) (hB : Measurable (Function.uncurry B))
    (hb : ∀ s x, |B s x| ≤ C) (hh : 0 ≤ h) (ζ : DirectNoise X Ω n) :
    let P := sectionPrimitive B h
    let R (s : ℝ) := recordSum z (B s) (Slice.past z F (NestedSampling.completed n s) ζ) -
      fluid π z n (NestedSampling.completed n s) (B s)
    IntervalIntegrable R volume 0 h ∧
      (∫ s in 0..h, R s) =
        (recordSum z (P 0) (Slice.past z F 0 ζ) - population n * ∫ x, P 0 x ∂π) +
        ∑ i ∈ Finset.range (NestedSampling.completed n h),
          (P ((i+1:ℝ)/population n) (eventBirth z F n i ζ) -
            inflow π z n i (P ((i+1:ℝ)/population n))) := by
  intro P R
  let a (i : ℕ) := (i+1:ℝ) / population n
  let J := Finset.range (NestedSampling.completed n h)
  let init (s : ℝ) := recordSum z (B s) (Slice.past z F 0 ζ) - population n * ∫ x, B s x ∂π
  let G (i : ℕ) (s : ℝ) := B s (eventBirth z F n i ζ) - inflow π z n i (B s)
  let U (i : ℕ) (s : ℝ) := if a i ≤ s then G i s else 0
  have hn : 0 < population n := by unfold population; positivity
  have clock (i : ℕ) (s : ℝ) : a i ≤ s ↔ i < NestedSampling.completed n s := by
    rw [show i < NestedSampling.completed n s ↔ i+1 ≤ ⌊population n*s⌋₊ from Iff.rfl,
      Nat.le_floor_iff' (Nat.succ_ne_zero _),Nat.cast_succ]
    exact div_le_iff₀' hn
  have step (i : ℕ) (hi : i ∈ J) : IntervalIntegrable (U i) volume 0 h ∧
      (∫ s in 0..h, U i s) = P (a i) (eventBirth z F n i ζ) - inflow π z n i (P (a i)) := by
    have ha := (clock i h).mpr (Finset.mem_range.mp hi)
    obtain ⟨hj,he⟩ := sectionPrimitive_integral (π.restrict {x | z x < radius n i}) hB hb ha
    have hx := test_integrable hB hb ha (eventBirth z F n i ζ)
    have hg : IntervalIntegrable (G i) volume (a i) h := hx.sub (hj.div_const _)
    obtain ⟨hu,hu'⟩ := integrate_from_event (by unfold a; positivity) ha hg
    refine ⟨hu,hu'.trans ?_⟩
    unfold G inflow
    rw [intervalIntegral.integral_sub hx (hj.div_const _),intervalIntegral.integral_div,he]
    rfl
  have eq : EqOn R (fun s => init s + ∑ i ∈ J, U i s) (Ioo 0 h) := by
    intro s hs
    have hsub : Finset.range (NestedSampling.completed n s) ⊆ J :=
      Finset.range_mono (Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2.le hn.le))
    have he : (∑ i ∈ Finset.range (NestedSampling.completed n s), G i s) =
        ∑ i ∈ J, U i s := by
      refine Eq.trans (Finset.sum_congr rfl (g := fun i => U i s) fun i hi =>
        (ite_eq_left ((clock i s).mpr (Finset.mem_range.mp hi))).symm) ?_
      exact Finset.sum_subset hsub (fun i _ hi =>
        ite_eq_right (fun h => hi (Finset.mem_range.mpr ((clock i s).mp h))))
    dsimp only
    rw [← he]
    unfold R init G fluid
    rw [record_birth_sum z (B s) F ζ (NestedSampling.completed n s),
      Finset.sum_sub_distrib]
    ring
  obtain ⟨hi,he⟩ := integrate_initial π z F hB hb hh ζ
  have hs : IntervalIntegrable (fun s => ∑ i ∈ J, U i s) volume 0 h := by
    rw [show (fun s => ∑ i ∈ J, U i s) = ∑ i ∈ J, U i by ext; simp]
    exact IntervalIntegrable.sum J (fun i hj => (step i hj).1)
  refine ⟨(hi.add hs).congr_uIoo (uIoo_of_le hh ▸ eq.symm),?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hh eq,intervalIntegral.integral_add hi hs,
    intervalIntegral.integral_finsetSum (fun i hj => (step i hj).1)]
  exact congrArg₂ (· + ·) he (Finset.sum_congr rfl fun i hj => (step i hj).2)

end ParticleReview.Growing
