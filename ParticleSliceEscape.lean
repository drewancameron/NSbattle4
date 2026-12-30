module

public import ParticlePoolVector
public import ParticleLocationRead

/-! # Control of the strict cut over a finite horizon

The cut at the last completed event is the smallest of the next
deletion ranks through that horizon. One bound on that rank controls
the whole history, with no union bound over the population-sized grid. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling Set
namespace ParticleReview.Slice
open Location Menu
variable {E : Type*} {z : E → ℝ}

def escape (z : E → ℝ) (c H : ℝ) (n : ℕ) : Set (History E n) :=
  {ξ | ∃ k ≤ completed n H, Pool.cut z (ξ k).1 (ξ k).2.1 < c ∨
    1 < Pool.cut z (ξ k).1 (ξ k).2.1}

variable [MeasurableSpace E]

theorem measurableSet_escape (hz : Measurable z) (c H : ℝ) (n : ℕ) :
    MeasurableSet (escape z c H n) := by
  rw [escape,ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  have hm : Measurable (fun ξ : History E n => Pool.cut z (ξ k).1 (ξ k).2.1) :=
    (Pool.measurable_cut hz n).comp
      ((measurable_pi_apply k).fst.prodMk (measurable_pi_apply k).snd.fst)
  exact (MeasurableSet.const _).inter ((measurableSet_lt hm measurable_const).union
    (measurableSet_lt measurable_const hm))

variable {d a : ℕ} {M : Model d} {π : Measure E}
    {K : (Fin a → Mix.Weight) → Fin M.T → Kernel E E}
    (D : Lift M π z K) [D.Joint] [D.Stable] [A : D.LipschitzFamily] [MeasurableEq E]
    (C : Selector E (Fin a → Mix.Weight)) {c H : ℝ}

theorem escape_rate (hH : 0 ≤ H) (hc : c < r H) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (targetLaw M π n).real
      (nativeHistory D C n ⁻¹' escape z c H n)) atTop (𝓝 0) := by
  let S := D.rule C
  have h := S.currentMass_rate A.W (A.envelope C H) (D.vector_selects C H) hH (sub_pos.mpr hc) p
  refine squeeze_zero (fun _ => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    (fun n => mul_le_mul_of_nonneg_left ?_ (by unfold population; positivity)) h
  have hm := (measurableSet_escape D.vector_measurable_rank c H n).preimage
    (measurable_nativeHistory D C n)
  unfold Measure.real
  rw [← (D.measurePreserving_inputs n).map_eq,Measure.map_apply
    (D.measurePreserving_inputs n).measurable hm]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [D.agreement_ae C n] with ω hω
  rintro ⟨k,hk,hbad⟩
  have he : Pool.cut z (D.targetLive C n (D.inputs n ω) k) (ω.2 k).1 = S.currentMass n ω k := by
    rw [Pool.cut,hω.victim k,hω.rank,← S.mass_deleted_succ n ω k]
    rfl
  change Pool.cut z (D.targetLive C n (D.inputs n ω) k) (ω.2 k).1 < c ∨
    1 < Pool.cut z (D.targetLive C n (D.inputs n ω) k) (ω.2 k).1 at hbad
  rw [he] at hbad
  have hlow := hbad.resolve_right (S.currentMass_bounds n ω k).2.not_gt
  change r H - c ≤ |S.currentMass n ω (completed n H) - r H|
  rw [abs_sub_comm]
  exact (sub_le_sub_left ((S.antitone_currentMass n ω hk).trans hlow.le) _).trans
    (le_abs_self _)

theorem escape_rate_of_history {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Ω n → History E n} {μ : ∀ n, Measure (Ω n)}
    (hH : 0 ≤ H) (hc : c < r H)
    (he : ∀ n, IdentDistrib (nativeHistory D C n) (P n) (targetLaw M π n) (μ n)) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (μ n).real (P n ⁻¹' escape z c H n)) atTop (𝓝 0) :=
  (escape_rate D C hH hc p).congr fun n => congrArg (population n ^ p * ·)
    (congrArg ENNReal.toReal ((he n).measure_mem_eq
      (measurableSet_escape D.vector_measurable_rank c H n)))

end ParticleReview.Slice
