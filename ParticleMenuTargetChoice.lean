module

public import ParticleMenuTracking
public import ParticleMenuCoupling
public import ParticleMenuNumbersTransfer
public import ParticleMenuNativeSpread

/-! # Menu choices and feature means under the native law

At every event the native choice uses the pre-deletion labelled cloud
and the fresh order. The coupling preserves its distribution exactly.
Uniform convergence of live means on the grid holds for every selector,
without assuming convergence of the choices themselves. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Menu.Lift
variable {d : ℕ} {E : Type*} [MeasurableSpace E] {ι : Type} [Fintype ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {M : Model d} {π : Measure E} {z : E → ℝ} {K : ι → Fin M.T → Kernel E E}
  (D : Lift M π z K) (C : Selector E ι)

/-- At almost every positive time the next native choice converges in
probability to the prescribed menu entry. -/
def Chooses (i : ℝ → ι) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun n => targetLaw M π n
    {ζ | C.c n (completed n s) (D.targetLive C n ζ (completed n s))
      (ζ.2 (completed n s)).1 ≠ i s}) atTop (𝓝 0)

/-- A nonempty class of target selectors tracking one measurable oracle.
The eligibility condition can use the native law and any metric on choices. -/
def Common [D.Joint] (Q : Selector E ι → Prop) : Prop :=
  ∃ O : MenuOracle M, (∃ C, Q C) ∧ ∀ C, Q C → (D.rule C).Follows O

theorem measurable_targetChoice (n k : ℕ) :
    Measurable (fun ζ : TargetNoise M E n => C.c n k (D.targetLive C n ζ k) (ζ.2 k).1) :=
  (C.measurable n k).comp ((D.measurable_targetLive C n k).prodMk
    ((measurable_pi_apply k).comp measurable_snd).fst)

variable [MeasurableEq E]

theorem choice_prob_eq (n k : ℕ) (j : ι) :
    runLaw M.toSamplerData n
      {ω | C.c n k (D.encode ∘ (D.rule C).live n ω k) (ω.2 k).1 ≠ j} =
    targetLaw M π n {ζ | C.c n k (D.targetLive C n ζ k) (ζ.2 k).1 ≠ j} := by
  refine D.transfer_measure C ((D.measurable_targetChoice C n k)
    (measurableSet_singleton j).compl) ?_
  intro ω h
  simp only [mem_ofPred_eq, h.live]
  rfl

theorem chooses_iff_agrees (i : ℝ → ι) : D.Chooses C i ↔ D.Agrees C i := by
  simp only [Chooses, Agrees, D.choice_prob_eq C]

theorem clock_chooses {i : ℝ → ι} (hg : GridStable i) : D.Chooses (clock E i) i :=
  (D.chooses_iff_agrees _ _).mpr (D.clock_agrees hg)

variable [Nonempty ι] {H s B : ℝ} {f : E → ℝ}

theorem common_of_gridStable {i : ℝ → ι} (hi : Measurable i) (hg : GridStable i) :
    D.Common (fun C => D.Chooses C i) :=
  ⟨D.oracle i hi, ⟨clock E i,D.clock_chooses hg⟩,
    fun C hC => ((D.chooses_iff_agrees C i).mp hC).follows hi⟩

/-- All post-replacement means up to a finite time, including the initial
cloud. The centering integral is over the target prior. -/
theorem targetLiveMean_uniform (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => targetLaw M π n {ζ | ∃ k ≤ completed n H,
      ε ≤ |D.targetLiveMean C n ζ k f - cutMean π z f ((k:ℝ) / population n)|}) atTop (𝓝 0) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hz : Measurable z := D.rank_eq i ▸ (D.presentation i).measurable_rank
  simp_rw [← D.fluidLiveMean_eq_cutMean hz hf]
  let g := f ∘ D.encode
  let S := D.rule C
  refine D.transfer_prob C (X := fun n => {ω | ∃ k ≤ completed n H,
    ε ≤ |S.liveMean n ω k g - fluidLiveMean M ((k:ℝ) / population n) g|}) ?_ ?_ ?_
  · intro n
    simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun k => ?_
    by_cases hk : k ≤ completed n H
    · simp only [hk, true_and]
      exact measurableSet_le measurable_const (continuous_abs.measurable.comp
        ((D.measurable_targetLiveMean C n k hf).sub_const _))
    · simp [hk]
  · intro n ω h
    simp only [mem_ofPred_eq, h.liveMean, S, g]
  obtain ⟨U,hU⟩ := D.rule_inputs C H
  have hm : Measurable g := hf.comp D.measurable_encode
  have hb' (x) : |g x| ≤ B := hb _
  have hi : Integrable g M.prior := .of_bound hm.aestronglyMeasurable B (ae_of_all _ hb')
  have hu := S.survivorMean_uniform (family D.schedule D.reversible) U hU hH hm hi (half_pos hε)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hsmall := (hN.const_div_atTop (2*B)).eventually_lt_const (half_pos hε)
  refine (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) ENNReal.zero_ne_top).mp ?_
  rw [ENNReal.toReal_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [hsmall] with n hn
  refine measureReal_mono ?_
  rintro ω ⟨k,hk,he⟩
  refine ⟨k,hk,?_⟩
  have hh := (S.abs_survivorMean_sub_liveMean n k ω hb').trans_lt hn
  have ht := abs_sub_le (S.liveMean n ω k g) (S.survivorMean n k ω g)
    (fluidLiveMean M ((k:ℝ) / population n) g)
  rw [abs_sub_comm (S.liveMean n ω k g) (S.survivorMean n k ω g)] at ht
  linarith only [hh,ht,he]

/-- At a fixed time the grid centre can be replaced by the exact strict cut. -/
theorem targetLiveMean_lln (hs : 0 ≤ s) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => targetLaw M π n {ζ |
      ε ≤ |D.targetLiveMean C n ζ (completed n s) f - cutMean π z f s|}) atTop (𝓝 0) := by
  have hu := D.targetLiveMean_uniform C hs hf hb (ε/2) (half_pos hε)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hz : Measurable z := D.rank_eq i ▸ (D.presentation i).measurable_rank
  have hc : Continuous (cutMean π z f) := by
    rw [← funext (D.fluidLiveMean_eq_cutMean hz hf)]
    exact continuous_fluidLiveMean_borel M (hf.comp D.measurable_encode) (fun x => hb (D.encode x))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Metric.tendsto_nhds.mp ((hc.tendsto s).comp (grid_tendsto hs))
    (ε/2) (half_pos hε)] with n hn
  apply measure_mono
  intro ζ hζ
  let k := completed n s
  refine ⟨k, le_rfl, ?_⟩
  have h : |cutMean π z f ((k:ℝ) / population n) - cutMean π z f s| < ε/2 := by
    rw [← Real.dist_eq]
    exact hn
  change ε ≤ |D.targetLiveMean C n ζ k f - cutMean π z f s| at hζ
  have ht := abs_sub_le (D.targetLiveMean C n ζ k f)
    (cutMean π z f ((k:ℝ) / population n)) (cutMean π z f s)
  linarith only [h,hζ,ht]

end ParticleReview.Menu.Lift
