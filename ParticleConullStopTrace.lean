module

public import ParticleConullStopped
public import ParticleConullRead

/-! # Reading uncapped strict stops from labelled trajectories

The deletion uses the victim in the pre-replacement cloud. The remainder
uses the whole cloud after the replacement. Positivity and boundedness
give a finite first comparison on every trajectory.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
open NestedSampling.RankPresentation (Sequence)
namespace ParticleReview.Conull
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] {P : Presentation S E} {δ H : ℝ}

namespace Payoff
open Presentation (TargetNoise traceLiveMean measurable_traceLiveMean)
variable (g : Payoff P)

def traceDead (n : ℕ) (ζ : Sequence E n) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, eventWeight n (j+1) * g.value (P.traceDeleted n ζ (j+1))

def traceClears (δ : ℝ) (n : ℕ) (ζ : Sequence E n) (k : ℕ) : Prop :=
  1 ≤ k ∧ remainingWeight n k * traceLiveMean n ζ k g.value < δ * g.traceDead n ζ k

open Classical in
def traceIndex (δ : ℝ) (n : ℕ) (ζ : Sequence E n) : ℕ :=
  if h : ∃ k, g.traceClears δ n ζ k then Nat.find h else 0

def traceObserved (δ : ℝ) (f : E → ℝ) (n : ℕ) (ζ : Sequence E n) : ℝ :=
  P.traceTotalAt (g.traceIndex δ n ζ / population n) f n ζ

theorem measurableSet_traceClears (δ : ℝ) (n k : ℕ) :
    MeasurableSet {ζ | g.traceClears δ n ζ k} := by
  have hd : Measurable (fun ζ => g.traceDead n ζ k) := Finset.measurable_fun_sum _ fun j _ =>
    (g.measurable.comp (P.measurable_traceDeleted n (j+1))).const_mul _
  exact (MeasurableSet.const _).inter (measurableSet_lt
    ((measurable_traceLiveMean n k g.measurable).const_mul _) (hd.const_mul δ))

theorem measurable_traceIndex (δ : ℝ) (n : ℕ) : Measurable (g.traceIndex δ n) := by
  classical
  let A := {ζ | ∃ k, g.traceClears δ n ζ k}
  have hm : Measurable (fun ζ : A => Nat.find ζ.2) := by
    apply measurable_find
    exact fun k => measurable_subtype_coe (g.measurableSet_traceClears δ n k)
  refine Measurable.dite hm measurable_const ?_
  unfold A
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion (g.measurableSet_traceClears δ n)

theorem measurable_traceObserved (δ : ℝ) {f : E → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (g.traceObserved δ f n) := by
  let Y (k : ℕ) := P.traceTotalAt (k / population n) f n
  have hm (k : ℕ) : Measurable (Y k) :=
    P.measurable_traceTotalAt (k / population n) hf n
  have hp : Measurable (fun q : Sequence E n × ℕ => Y q.2 q.1) :=
    measurable_from_prod_countable_left hm
  have he : g.traceObserved δ f n = (fun q : Sequence E n × ℕ =>
      Y q.2 q.1) ∘ (fun ζ => (ζ,g.traceIndex δ n ζ)) := rfl
  rw [he]
  exact hp.comp (measurable_id.prodMk (g.measurable_traceIndex δ n))

theorem traceClears_draw (δ : ℝ) (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) :
    g.traceClears δ n (P.simSequence P.draw n ζ) k ↔ g.clears δ n ζ k := by
  simp only [traceClears, traceDead, clears, live, dead, traceLiveMean,
    Presentation.traceLive, Presentation.traceDeleted, Presentation.traceSlot,
    Presentation.simSequence, P.simLive_draw, Presentation.targetLiveMean,
    Presentation.targetDeleted]

theorem traceIndex_draw (δ : ℝ) (n : ℕ) (ζ : TargetNoise M E n) :
    g.traceIndex δ n (P.simSequence P.draw n ζ) = g.index δ n ζ := by
  classical
  unfold traceIndex index
  split_ifs with h₁ h₂ h₂
  · exact Nat.find_congr' (fun {k} => g.traceClears_draw δ n ζ k)
  · exact False.elim (h₂ ((exists_congr (g.traceClears_draw δ n ζ)).mp h₁))
  · exact False.elim (h₁ ((exists_congr (g.traceClears_draw δ n ζ)).mpr h₂))
  · rfl

theorem traceObserved_draw (δ : ℝ) (f : E → ℝ) (n : ℕ) (ζ : TargetNoise M E n) :
    g.traceObserved δ f n (P.simSequence P.draw n ζ) = g.observed δ f n ζ := by
  rw [traceObserved, g.traceIndex_draw, observed]
  simp only [Presentation.traceTotalAt, Presentation.targetTotalAt, traceLiveMean,
    Presentation.traceLive, Presentation.traceDeleted, Presentation.traceSlot,
    Presentation.simSequence, P.simLive_draw, Presentation.targetLiveMean,
    Presentation.targetDeleted]

theorem traceStop_exists (hδ : 0 < δ) (n : ℕ) (ζ : Sequence E n) :
    ∃ k, g.traceClears δ n ζ k := by
  obtain ⟨C,hC⟩ := g.bounded
  have hC0 : 0 < C := (abs_pos.mpr (g.pos (P.encode 0)).ne').trans_le (hC _)
  have step k := mul_pos (eventWeight_succ_pos n k) (g.pos (P.traceDeleted n ζ (k+1)))
  have hd : Monotone (g.traceDead n ζ) := monotone_nat_of_le_succ fun k => by
    rw [traceDead,traceDead,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (step k).le
  have h1 : 0 < g.traceDead n ζ 1 := by simpa [traceDead] using step 0
  have hu (k : ℕ) : traceLiveMean n ζ k g.value ≤ C := by
    rw [traceLiveMean, div_le_iff₀ (by unfold population; positivity)]
    calc
      _ ≤ ∑ _ : Label n, C := Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans (hC (Presentation.traceLive n ζ k i))
      _ = _ := by simp [Label, population, mul_comm]
  have hpos := div_pos (mul_pos hδ h1) hC0
  obtain ⟨j,hj⟩ := exists_nat_gt (-(Real.log (δ * g.traceDead n ζ 1 / C) * (n+2:ℝ)))
  have hw : remainingWeight n (j+1) < δ * g.traceDead n ζ 1 / C := by
    unfold remainingWeight
    conv_rhs => rw [← Real.exp_log hpos]
    apply Real.exp_lt_exp.mpr
    apply (div_lt_iff₀ (by positivity : 0 < (n+2:ℝ))).mpr
    push_cast
    linarith
  exact ⟨j+1,by omega,(mul_le_mul_of_nonneg_left (hu (j+1))
    (show 0 ≤ remainingWeight n (j+1) from (Real.exp_pos _).le)).trans_lt
      (((lt_div_iff₀ hC0).mp hw).trans_le
        (mul_le_mul_of_nonneg_left (hd (show 1 ≤ j+1 by omega)) hδ.le))⟩

theorem traceIndex_first (hδ : 0 < δ) (n : ℕ) (ζ : Sequence E n) :
    g.traceClears δ n ζ (g.traceIndex δ n ζ) ∧
      ∀ k < g.traceIndex δ n ζ, ¬ g.traceClears δ n ζ k := by
  classical
  have he := g.traceStop_exists hδ n ζ
  rw [traceIndex, dite_eq_left he]
  exact ⟨Nat.find_spec he, fun _ hk => Nat.find_min he hk⟩

end Payoff

namespace Stopped

def traceObserved : Stopped P H → (n : ℕ) → Sequence E n → ℝ
  | .fixed q _ => P.traceStatistic q
  | .stopped g (δ := δ) _ _ _ _ f _ _ => g.traceObserved δ f

variable (q : Stopped P H)

theorem measurable_traceObserved (n : ℕ) : Measurable (q.traceObserved n) := by
  cases q with
  | fixed => exact P.measurable_traceStatistic _ _
  | stopped g _ _ _ _ _ hf _ => exact g.measurable_traceObserved _ hf _

theorem traceObserved_draw (n : ℕ) (ζ : Presentation.TargetNoise M E n) :
    q.traceObserved n (P.simSequence P.draw n ζ) = q.observed n ζ := by
  cases q with
  | fixed => exact P.traceStatistic_draw _ _ _
  | stopped g _ _ _ _ f _ _ => exact g.traceObserved_draw _ f n ζ

end Stopped
end ParticleReview.Conull
