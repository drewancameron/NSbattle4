module

public import ParticleLocationReports

/-! # Reading the stopped reports from a labelled history

Entry k records the cloud after k replacements and the fresh order and
parent index for the next event. The deleted mark is read from that cloud
using that order. Neither the birth noise nor the fitted parameters enter
the readouts. On a miss the uncapped search reports index zero and the
finite search reports the deadline itself. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open Menu

abbrev History (E : Type*) (n : ℕ) := ℕ → (Label n → E) × OrderCode n × Fin (n+1)

variable {E : Type*} {z u L : E → ℝ}

namespace History

def liveMean (u : E → ℝ) (n k : ℕ) (ζ : History E n) : ℝ :=
  (∑ i, u ((ζ k).1 i)) / (n+2 : ℝ)

def deadSum (z u : E → ℝ) (n k : ℕ) (ζ : History E n) : ℝ :=
  ∑ i ∈ Finset.range k, eventWeight n (i+1) *
    u ((ζ i).1 (victimRank z (ζ i).1 (ζ i).2.1))

def total (z u : E → ℝ) (n k : ℕ) (ζ : History E n) : ℝ :=
  deadSum z u n k ζ + remainingWeight n k * liveMean u n k ζ

def posterior (z L u : E → ℝ) (n k : ℕ) (ζ : History E n) : ℝ :=
  if total z L n k ζ = 0 then 0 else total z (fun x => L x * u x) n k ζ / total z L n k ζ

def gap (z L : E → ℝ) (δ : ℝ) (n k : ℕ) (ζ : History E n) : ℝ :=
  remainingWeight n k * liveMean L n k ζ - δ * deadSum z L n k ζ

/-- First strict hit after at least one replacement, or zero on a miss. -/
def index (z L : E → ℝ) (δ : ℝ) (n : ℕ) (ζ : History E n) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ gap z L δ n k ζ < 0 then Nat.find h else 0

/-- Finite search including a possible strict hit at the last event. -/
def deadline (z L : E → ℝ) (δ b : ℝ) (n : ℕ) (ζ : History E n) : ℕ :=
  let J := (Finset.Icc 1 (completed n b)).filter (fun k => gap z L δ n k ζ < 0)
  if h : J.Nonempty then J.min' h else completed n b

variable [MeasurableSpace E]

theorem measurable_liveMean (hu : Measurable u) (n k : ℕ) : Measurable (liveMean u n k) :=
  (Finset.measurable_fun_sum _ fun i _ =>
    hu.comp ((measurable_pi_apply i).comp (measurable_pi_apply k).fst)).div_const _

theorem measurable_deadSum (hz : Measurable z) (hu : Measurable u) (n k : ℕ) :
    Measurable (deadSum z u n k) := by
  apply Finset.measurable_fun_sum
  intro i _
  have hi : Measurable (fun ζ : History E n => ζ i) := measurable_pi_apply i
  have hv := (measurable_victimRank hz n).comp (hi.fst.prodMk hi.snd.fst)
  exact (hu.comp ((measurable_from_prod_countable_left
    (f := fun p : (Label n → E) × Label n => p.1 p.2) measurable_pi_apply).comp
    (hi.fst.prodMk hv))).const_mul _

theorem measurable_total (hz : Measurable z) (hu : Measurable u) (n k : ℕ) :
    Measurable (total z u n k) :=
  (measurable_deadSum hz hu n k).add ((measurable_liveMean hu n k).const_mul _)

theorem measurable_posterior (hz : Measurable z) (hL : Measurable L) (hu : Measurable u)
    (n k : ℕ) : Measurable (posterior z L u n k) := by
  have hm := measurable_total hz hL n k
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const
    ((measurable_total hz (hL.mul hu) n k).div hm)

theorem measurable_total_index (hz : Measurable z) (hu : Measurable u)
    {n : ℕ} {J : History E n → ℕ} (hJ : Measurable J) :
    Measurable (fun ζ => total z u n (J ζ) ζ) :=
  (measurable_from_prod_countable_left
    (f := fun q : History E n × ℕ => total z u n q.2 q.1)
    (measurable_total hz hu n)).comp (measurable_id.prodMk hJ)

theorem measurable_posterior_index (hz : Measurable z) (hL : Measurable L) (hu : Measurable u)
    {n : ℕ} {J : History E n → ℕ} (hJ : Measurable J) :
    Measurable (fun ζ => posterior z L u n (J ζ) ζ) :=
  (measurable_from_prod_countable_left
    (f := fun q : History E n × ℕ => posterior z L u n q.2 q.1)
    (measurable_posterior hz hL hu n)).comp (measurable_id.prodMk hJ)

theorem measurable_gap (hz : Measurable z) (hL : Measurable L) (δ : ℝ) (n k : ℕ) :
    Measurable (gap z L δ n k) :=
  ((measurable_liveMean hL n k).const_mul _).sub ((measurable_deadSum hz hL n k).const_mul δ)

theorem measurable_index (hz : Measurable z) (hL : Measurable L) (δ : ℝ) (n : ℕ) :
    Measurable (index z L δ n) := by
  classical
  let p (ζ : History E n) (k : ℕ) := 1 ≤ k ∧ gap z L δ n k ζ < 0
  let S := {ζ | ∃ k, p ζ k}
  have hp (k : ℕ) : MeasurableSet {ζ | p ζ k} :=
    (MeasurableSet.const _).inter (measurableSet_lt (measurable_gap hz hL δ n k) measurable_const)
  have hS : MeasurableSet S := by
    rw [show S = ⋃ k, {ζ | p ζ k} by ext ζ; simp [S]]
    exact MeasurableSet.iUnion hp
  have hf := measurable_find (p := fun ζ : S => p ζ.val) (fun ζ => ζ.property)
    (fun k => measurable_subtype_coe (hp k))
  exact hf.dite (measurable_const (a := (0:ℕ))) hS

theorem measurable_deadline (hz : Measurable z) (hL : Measurable L) (δ b : ℝ) (n : ℕ) :
    Measurable (deadline z L δ b n) := by
  let J (ζ : History E n) := (Finset.Icc 1 (completed n b)).filter (fun k => gap z L δ n k ζ < 0)
  have hJ : Measurable J := by
    apply measurable_finset_iff.mpr
    intro k
    simp only [J,Finset.mem_filter]
    exact measurableSet_setOfPred.mp ((MeasurableSet.const _).inter
      (measurableSet_lt (measurable_gap hz hL δ n k) measurable_const))
  let first (s : Finset ℕ) := if h : s.Nonempty then s.min' h else completed n b
  exact (show Measurable first from .of_discrete).comp hJ

end History

variable {d : ℕ} {M : Model d} [MeasurableSpace E] {π : Measure E}
    {ι : Type} [MeasurableSpace ι] {K : ι → Fin M.T → Kernel E E}
    (D : Lift M π z K) (C : Selector E ι)

def nativeHistory (n : ℕ) (ζ : TargetNoise M E n) : History E n :=
  fun k => (D.targetLive C n ζ k,(ζ.2 k).1,(ζ.2 k).2.1)

theorem measurable_nativeHistory [D.Joint] (n : ℕ) : Measurable (nativeHistory D C n) := by
  apply Measurable.of_eval
  intro k
  have hb : Measurable (fun ζ : TargetNoise M E n => ζ.2 k) := measurable_snd.eval
  exact (D.measurable_targetLive C n k).prodMk (hb.fst.prodMk hb.snd.fst)

namespace History

@[simp] theorem total_native (u : E → ℝ) (n k : ℕ) (ζ : TargetNoise M E n) :
    total z u n k (nativeHistory D C n ζ) = D.targetTotal C n ζ k u := rfl

@[simp] theorem posterior_native (L u : E → ℝ) (n k : ℕ) (ζ : TargetNoise M E n) :
    posterior z L u n k (nativeHistory D C n ζ) = D.targetPosterior C L u n ζ k := rfl

@[simp] theorem index_native (L : E → ℝ) (δ : ℝ) (n : ℕ) (ζ : TargetNoise M E n) :
    index z L δ n (nativeHistory D C n ζ) = D.targetIndex C L δ n ζ := rfl

@[simp] theorem deadline_native (L : E → ℝ) (δ b : ℝ) (n : ℕ) (ζ : TargetNoise M E n) :
    deadline z L δ b n (nativeHistory D C n ζ) = D.deadlineIndex C L δ b n ζ := rfl

end History
end ParticleReview.Location
