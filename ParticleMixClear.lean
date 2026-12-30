module

public import ParticleMixPrior
public import ParticleGateTracking
import ParticleAdaptiveCutoff
import RecordCutSupBounds

/-! # Permanent clearance of a larger rank cut

Suppose a property holds almost everywhere below rank a, with a strictly
larger than the fluid mass at time s. Except on an event smaller than any
fixed inverse population power, every label has the property at completed
time s and at every later event. The common conull set protects the whole
trajectory, and the current maximum rank never increases. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology NestedSampling
namespace ParticleReview.Menu.Lift

variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {π : Measure E} {z : E → ℝ}

section General
variable {ι : Type} [MeasurableSpace ι] {K : ι → Fin M.T → Kernel E E}
    (D : Lift M π z K) [D.Joint] [D.Stable] (C : Selector E ι) {s a : ℝ}
    {J : Type} (W : WalkFamily M J) (U : (D.rule C).Envelope s) (hU : (D.rule C).Selects W s)

include W U hU in
/-- The property on the lifted row can be arbitrary off the strict cut.
One event controls every later live cloud, including repeated positions. -/
theorem clear_rate_of_selects (hs : 0 ≤ s) (ha : r s < a) (u : Point d → Prop)
    (hu : ∀ᵐ v ∂M.prior, M.mass v < a → u v) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real
      {ω | ∃ k ≥ completed n s, ¬ ∀ j, u ((D.rule C).live n ω k j)}) atTop (𝓝 0) := by
  let A := D.rule C
  let q := 2*(p+1)
  have hq : 0 < q := by unfold q; positivity
  have hg := sub_pos.mpr ha
  obtain ⟨B,_,hB⟩ := A.scaledCurrentCutoff_moments_order W U hU q hq hs
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hN.const_div_atTop (B^q / (a-r s)^q))
    (fun n => mul_nonneg (by unfold population; positivity) measureReal_nonneg) ?_
  intro n
  have hp : 0 < population n := by unfold population; positivity
  let X := A.scaledCurrentCutoffSup n s
  let b := Real.sqrt (population n) * (a-r s)
  have hb : 0 ≤ b := by unfold b; positivity
  have hX (ω) : 0 ≤ X ω :=
    (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)).trans
      (A.le_scaledCurrentCutoffSup n ω (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩))
  obtain ⟨hi,hint⟩ := integral_nonneg_pow_bound hq hX (hB n).1 (hB n).2.1
  have htail := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω =>
    pow_nonneg (hX ω) q) hi (b^q)
  have hbound : b^q * (runLaw M.toSamplerData n).real
      {ω | ∃ k ≥ completed n s, ¬ ∀ j, u (A.live n ω k j)} ≤ B^q := by
    refine le_trans ?_ (htail.trans hint)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb _)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [D.agreement_ae_of_conull C hu n] with ω hω
    rintro ⟨k,hk,hbad⟩
    have hcut : a ≤ A.currentMass n ω (completed n s) := by
      by_contra! h
      exact hbad fun j => (hω.2 k).1 j
        (((A.mass_live_le_currentMass n ω k j).trans (A.antitone_currentMass n ω hk)).trans_lt h)
    refine pow_le_pow_left₀ hb ?_ q
    refine le_trans ?_ (A.le_scaledCurrentCutoffSup n ω (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩))
    exact mul_le_mul_of_nonneg_left ((sub_le_sub_right hcut _).trans (le_abs_self _))
      (Real.sqrt_nonneg _)
  have he : b^q = population n ^ p * population n * (a-r s)^q := by
    unfold b
    rw [mul_pow]
    congr 1
    rw [show q = 2*(p+1) from rfl,pow_mul,Real.sq_sqrt hp.le,pow_succ]
  rw [le_div_iff₀ hp,le_div_iff₀ (pow_pos hg q)]
  rw [he] at hbound
  exact le_trans (le_of_eq (by ring)) hbound

include W U hU in
/-- Native clearance at every later index. The property depends only
on the target point and the selector can choose any predictable parameter. -/
theorem clear_native_rate_of_selects (hs : 0 ≤ s) (ha : r s < a) (P : E → Prop)
    (hP : MeasurableSet {y | P y}) (hu : ∀ᵐ v ∂M.prior, M.mass v < a → P (D.encode v)) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (targetLaw M π n).real
      {ζ | ∃ k ≥ completed n s, ¬ ∀ j, P (D.targetLive C n ζ k j)}) atTop (𝓝 0) := by
  have h := D.clear_rate_of_selects C W U hU hs ha (fun v => P (D.encode v)) hu p
  refine h.congr fun n => congrArg (population n ^ p * ·) (congrArg ENNReal.toReal ?_)
  refine D.transfer_measure C ?_ ?_
  · rw [ofPred_exists]
    refine MeasurableSet.iUnion fun k => ?_
    by_cases hk : k ≥ completed n s
    · simp only [hk,true_and]
      apply MeasurableSet.compl
      change MeasurableSet {ζ | ∀ j, P (D.targetLive C n ζ k j)}
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun j =>
        hP.preimage ((measurable_pi_apply j).comp (D.measurable_targetLive C n k))
    · simp [hk]
  · intro ω hω
    simp only [mem_ofPred_eq,hω.live]
    rfl

end General

section Vector
variable {m : ℕ} {K : (Fin m → Mix.Weight) → Fin M.T → Kernel E E}
    (D : Lift M π z K) [D.Joint] [D.Stable] [F : D.LipschitzFamily]
    (C : Selector E (Fin m → Mix.Weight)) {s a : ℝ}

/-- Uniform clearance for any predictable vector choice in the family. -/
theorem vector_clear_native_rate (hs : 0 ≤ s) (ha : r s < a) (P : E → Prop)
    (hP : MeasurableSet {y | P y}) (hu : ∀ᵐ v ∂M.prior, M.mass v < a → P (D.encode v)) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (targetLaw M π n).real
      {ζ | ∃ k ≥ completed n s, ¬ ∀ j, P (D.targetLive C n ζ k j)}) atTop (𝓝 0) :=
  D.clear_native_rate_of_selects C F.W (F.envelope C s) (D.vector_selects C s) hs ha P hP hu p

end Vector

variable {K : Bool → Fin M.T → Kernel E E}
    (D : Lift M π z K) (C : Selector E Mix.Weight) {s a : ℝ}

/-- The property on the lifted row can be arbitrary off the strict cut.
One event controls every later live cloud, including repeated positions. -/
theorem mix_clear_rate (hs : 0 ≤ s) (ha : r s < a) (u : Point d → Prop)
    (hu : ∀ᵐ v ∂M.prior, M.mass v < a → u v) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real
      {ω | ∃ k ≥ completed n s, ¬ ∀ j, u ((D.mixed.rule C).live n ω k j)}) atTop (𝓝 0) := by
  obtain ⟨U,hU⟩ := D.mix_inputs C s
  exact D.mixed.clear_rate_of_selects C D.mixFamily U hU hs ha u hu p

theorem mix_clear (hs : 0 ≤ s) (ha : r s < a) (u : Point d → Prop)
    (hu : ∀ᵐ v ∂M.prior, M.mass v < a → u v) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ¬ ∀ j, u ((D.mixed.rule C).live n ω (completed n s) j)}) atTop (𝓝 0) := by
  have ht := D.mix_clear_rate C hs ha u hu 0
  simp only [pow_zero,one_mul] at ht
  refine (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) ENNReal.zero_ne_top).mp ?_
  rw [ENNReal.toReal_zero]
  refine squeeze_zero (fun n => ENNReal.toReal_nonneg) ?_ ht
  intro n
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono fun ω hω => ⟨_,le_rfl,hω⟩

/-- Native clearance at every later index. The property depends only
on the target point and the selector can choose any predictable weight. -/
theorem mix_clear_native_rate (hs : 0 ≤ s) (ha : r s < a) (P : E → Prop)
    (hP : MeasurableSet {y | P y}) (hu : ∀ᵐ v ∂M.prior, M.mass v < a → P (D.encode v)) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (targetLaw M π n).real
      {ζ | ∃ k ≥ completed n s, ¬ ∀ j, P (D.mixed.targetLive C n ζ k j)}) atTop (𝓝 0) := by
  obtain ⟨U,hU⟩ := D.mix_inputs C s
  exact D.mixed.clear_native_rate_of_selects C D.mixFamily U hU hs ha P hP hu p

end ParticleReview.Menu.Lift
