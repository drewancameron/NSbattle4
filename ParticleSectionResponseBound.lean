module

public import ParticleSectionResponseLocal

/-! # A pathwise bound for the backward comparison

For the original mark both centred masks move. For the primitive only
the section mask moves. The same realised maximum is used in all three
differences. No shell derivative is used. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
open Real (exp sqrt)
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {B : ℝ → X → ℝ} {H K s : ℝ} {n j : ℕ}

private theorem response_errors {w A U V T C P t c p d e b q : ℝ}
    (hw : |w| ≤ 1) (he : A = w * (t-c) + p)
    (hd : |d - (w * U + V)| ≤ 2 + 2*K)
    (hu : |U - (T-C)| ≤ 1 + 2*b + 2*q)
    (hv : |V - P| ≤ 1 + b + (1+K)*q)
    (ht : |T-t| ≤ e) (hc : |C-c| ≤ e) (hp : |P-p| ≤ e) :
    |A-d| ≤ 3*e + (4 + 2*K + 3*b + (3+K)*q) := by
  have hw' : |w * (U - (t-c))| ≤ 1 + 2*b + 2*q + 2*e := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hw).trans ?_
    rw [abs_le] at hu ht hc ⊢
    constructor <;> linarith
  rw [abs_le] at hw' hd hv hp ⊢
  constructor <;> linarith only [he,hw'.1,hw'.2,hd.1,hd.2,hv.1,hv.2,hp.1,hp.2]

attribute [local irreducible] Slice.past recordSum fluid

theorem SectionRun.response_bound (S : SectionRun π μ ν D Q z F)
    (E : SectionEquation D Q z f B H K) (hs : s ∈ Icc 0 H)
    {b M e : ℝ} {ζ : DirectNoise X Ω n} :
    let i := NestedSampling.completed n s
    let o := (ζ.2 i).1
    let t := Slice.past z F i ζ
    let a := cut z t.2 o
    let r := exp (-s)
    let P := sectionPrimitive B H s
    let R := fun g => recordSum z g t - fluid π z n i g
    PastOrdered z t → MeshGood D Q z t b → a ∈ Icc (0:ℝ) 1 →
    RootGood π z F f n H M ζ →
    |R (maskedStep D Q z a f) - R (maskedStep D Q z r f)| ≤ e →
    |R (fun x => if z x < a then f x else 0) - R (fun x => if z x < r then f x else 0)| ≤ e →
    |R (maskedStep D Q z a P) - R (maskedStep D Q z r P)| ≤ e →
    |responseError π μ z F f B H s ζ| ≤
      3*e + (4 + 2*K + 3*b + (3+K) * exp (2*H) * (3*M+1)^2 / population n) := by
  intro i o t a r P R ho hg ha hroot ht hc hp
  obtain ⟨hi,hl,_,_,_⟩ := response_clock n hs
  have hj := event_time_le E.horizon hi
  have h1 := S.cancel E.mark E.unit ho hg o ha hj
  have h2 := S.response_prediction E hs ho hg o ha hj hl
  have hw : |r| ≤ 1 := (abs_of_pos (Real.exp_pos _)).trans_le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))
  let q := population n * exp (2*H) * |a-radius n i|^2
  have hn : 0 < population n := by unfold population; positivity
  have hk := E.nonneg
  have hq : (3+K)*q ≤ (3+K) * exp (2*H) * (3*M+1)^2 / population n := by
    rw [le_div_iff₀ hn]
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hn.le) ((hroot i hi).2 o) 2
    exact (le_of_eq (by unfold q a t i; ring)).trans
      (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (3+K) * exp (2*H)))
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl hq))
  rw [mul_assoc 2 (population n),mul_assoc 2] at h1
  dsimp only at h2
  rw [mul_assoc (1+K) (population n),mul_assoc (1+K)] at h2
  exact response_errors (q := q) hw (S.response_equation E hs t) (S.response_step_gap E hs ζ)
    h1 h2 ht hc hp

end ParticleReview.Growing
