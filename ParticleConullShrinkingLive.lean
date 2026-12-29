module

public import ParticleConullTransfer
public import ParticleConullPathHit
import all ParticleConullRow

/-! # Late live averages from a prior-almost-sure peak condition

First put every live label at every event in the full-measure set where
the mark is large near rank zero. A successful strict cut then controls
all later clouds. Exceptional target seeds need satisfy no rank bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
    [MeasurableEq E] (P : Presentation S E) {f : E → ℝ} {ε : ℝ}

/-- Every predicate true almost surely under the target prior holds
simultaneously at all live labels. The stable set is refined on the
smooth side, using only reversibility of the smooth schedule. -/
theorem targetLive_prior_ae (hrev : S.Reversible) {p : E → Prop}
    (hp : ∀ᵐ y ∂P.prior, p y) (n : ℕ) :
    ∀ᵐ ζ ∂P.targetLaw n, ∀ k i, p (P.targetLive n ζ k i) := by
  obtain ⟨B,hB,hmB,hBp⟩ := hp.exists_measurable_mem
  have hfull : ∀ᵐ x ∂M.prior, P.encode x ∈ B :=
    ae_of_ae_map P.measurable_encode.aemeasurable (p := fun y => y ∈ B) hB
  obtain ⟨A,hm,ha,hg,hs⟩ := exists_stable_of_reversible S.kernel S.markov hrev
    ((P.rank_encode.and (ae_all_iff.mpr P.intertwine)).and hfull)
  have hA : P.StableSeeds A := by
    intro x hx
    refine ⟨(hg x hx).1.1, fun i => ?_⟩
    have hdraw : Measurable (S.draw i x) := (S.measurable_draw i).of_uncurry_left
    have h := hs x hx i
    rw [← S.law i x] at h
    exact (ae_of_ae_map hdraw.aemeasurable h).and ((hg x hx).1.2 i)
  have ht : MeasurableSet {ζ : TargetNoise M E n | ∀ k i, P.targetLive n ζ k i ∈ B} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun i =>
      hmB.preimage ((measurable_pi_apply i).comp (P.measurable_targetLive n k))
  suffices h : ∀ᵐ ζ ∂P.targetLaw n, ∀ k i, P.targetLive n ζ k i ∈ B from
    h.mono fun _ hζ k i => hBp _ (hζ k i)
  have hi := P.measurePreserving_inputs n
  rw [← hi.map_eq, ae_map_iff hi.measurable.aemeasurable ht]
  filter_upwards [initial_good ha n, ae_all_iff.mpr (P.coupled_next hm hA n),
    P.targetLive_inputs_ae hrev n] with ω h0 he hl
  have hx (k : ℕ) : ∀ i, S.live n ω k i ∈ A := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro i
      simp only [RefreshSchedule.live, Function.update_apply]
      split
      · exact (he k ih _).1
      · exact ih i
  intro k i
  rw [hl.1]
  exact (hg _ (hx k i)).2

/-- One deterministic horizon for each accuracy, simultaneously valid
at every polynomial order and for every subsequent completed index. -/
theorem liveMean_tail (hrev : S.Reversible)
    (hpeak : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ y ∂P.prior, P.rank y < r B → 1 - ε < f y)
    (hε : 0 < ε) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, ∀ n,
      (P.targetLaw n).real {ζ | ∃ k, completed n H ≤ k ∧
        P.targetLiveMean n ζ k f ≤ 1 - ε} ≤ C / (Real.sqrt (population n))^p := by
  obtain ⟨B,hB,hcut⟩ := hpeak ε hε
  have hH : B < B + 1 := by linarith
  refine ⟨B + 1,hB.trans hH.le,fun p hp => ?_⟩
  obtain ⟨C,_,hc⟩ := P.target_simultaneous_failure_bound hrev hB hH p hp
  refine ⟨C,fun n => le_trans ?_ (hc n)⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [P.targetLive_prior_ae hrev hcut n] with ζ hζ
  rintro ⟨k,hk,hbad⟩
  refine ⟨B,⟨hB,le_rfl⟩,?_⟩
  rw [targetHitSuccess, decide_eq_false_iff_not]
  intro hj
  have hq := (P.antitone_targetCurrentMass n ζ hk).trans_lt hj
  have hl (i : Label n) : 1 - ε < f (P.targetLive n ζ k i) :=
    hζ k i ((Finset.le_sup' (fun j => P.rank (P.targetLive n ζ k j))
      (Finset.mem_univ i)).trans_lt hq)
  apply hbad.not_gt
  rw [targetLiveMean, lt_div_iff₀ (by unfold population; positivity)]
  calc
    _ = ∑ _ : Label n, (1 - ε) := by simp [Label, population, mul_comm, sub_mul]
    _ < _ := Finset.sum_lt_sum (fun i _ => (hl i).le) ⟨0,Finset.mem_univ _,hl 0⟩

end ParticleReview.Conull.Presentation
