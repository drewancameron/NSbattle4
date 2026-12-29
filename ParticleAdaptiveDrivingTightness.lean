module

public import ParticleAdaptiveDrivingIncrement
public import ParticleAdaptiveDrivingDrift
public import FixedRecordPathTightness

/-! # Joint tightness of the actual fixed-test paths (G3.47–48) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

def fixedRecordPath (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) : C(ClockInterval H, ℝ) :=
  ⟨fun t => S.centeredRecord n ω t f, S.continuous_centeredRecord_bounded n ω hH hf bf.choose_spec⟩

theorem measurable_fixedRecordPath (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Measurable (S.fixedRecordPath n hH hf bf) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ =>
    S.measurable_centeredRecord_param n measurable_id measurable_const
      (f := fun _ => f) (hf.comp measurable_snd)

def fixedInnovationPath (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) : C(ClockInterval H, ℝ) :=
  S.fixedRecordPath n hH hf bf ω - S.driftPath n hH hf bf.choose_spec ω

@[simp] theorem fixedInnovationPath_apply (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    S.fixedInnovationPath n hH hf bf ω t = S.scaledBirthInnovation n false f ω t := by
  change S.centeredRecord n ω t f - (S.centeredRecord n ω t f - _) = _
  exact sub_sub_cancel _ _

theorem measurable_fixedInnovationPath (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Measurable (S.fixedInnovationPath n hH hf bf) :=
  (S.measurable_fixedRecordPath n hH hf bf).sub (S.measurable_driftPath n hH hf bf.choose_spec)

theorem isTightMeasureSet_fixedInnovationPath {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (S.fixedInnovationPath n hH hf bf)) := by
  refine isTightMeasureSet_of_fourth_increments hH _ _ (fun n => S.measurable_fixedInnovationPath n hH hf bf)
    ?_ (B := 64 * bf.choose^4) ?_ ?_
  · intro n ω
    simp [scaledBirthInnovation, birthNoiseAt, completed, birthNoiseSum]
  · positivity
  · intro n s t
    simp only [fixedInnovationPath_apply]
    exact ⟨S.integrable_scaledBirthInnovation_sub_pow_four n hf bf.choose_spec s.2.1 t.2.1,
      S.integral_scaledBirthInnovation_sub_pow_four_le n hf bf.choose_spec s.2.1 t.2.1⟩

/-- Initialization, centered record, interpolated birth innovation, and their
source (initialization plus innovation), in the order of G3.48. -/
def fixedRecordSourceTuple (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) : FixedRecordSourceTuple H :=
  let I := Real.sqrt (population n) * (S.liveMean n ω 0 f - ∫ x, f x ∂M.prior)
  let W := S.fixedInnovationPath n hH hf bf ω
  (I, S.fixedRecordPath n hH hf bf ω, W, ContinuousMap.const _ I + W)

/-- The last path in G3.48 is the source of G3.4, with the same initialization
and the fractional birth in the current cell. -/
theorem fixedRecordSourceTuple_source_apply (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    (S.fixedRecordSourceTuple n hH hf bf ω).2.2.2 t = S.interpolatedSource n f ω t := by
  change _ + S.fixedInnovationPath n hH hf bf ω t = _
  rw [fixedInnovationPath_apply]
  rfl

theorem isTightMeasureSet_fixedRecordSourceTuple {P : Type} (W : WalkFamily M P) {H : ℝ}
    (E : S.Envelope H) (hsel : S.Selects W H) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (S.fixedRecordSourceTuple n hH hf bf)) := by
  let T := C(ClockInterval H, ℝ)
  let X (n : ℕ) (ω : Noise M.toSamplerData n) : Bool → T
    | false => S.driftPath n hH hf bf.choose_spec ω
    | true => S.fixedInnovationPath n hH hf bf ω
  have hm (n) (b) : Measurable fun ω => X n ω b := by
    cases b
    · exact S.measurable_driftPath n hH hf bf.choose_spec
    · exact S.measurable_fixedInnovationPath n hH hf bf
  have ht : ∀ b, IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (fun ω => X n ω b)) := by
    intro b
    cases b
    · exact S.isTightMeasureSet_driftPath W E hsel hH hf bf.choose_spec
    · exact S.isTightMeasureSet_fixedInnovationPath hH hf bf
  let z : ClockInterval H := ⟨0, le_rfl, hH⟩
  let F (x : Bool → T) : FixedRecordSourceTuple H :=
    (x false z, x false + x true, x true, ContinuousMap.const _ (x false z) + x true)
  have hz : Continuous (fun x : Bool → T => x false z) := (continuous_eval_const z).comp (continuous_apply false)
  have hc : Continuous F := hz.prodMk (((continuous_apply false).add (continuous_apply true)).prodMk
    ((continuous_apply true).prodMk ((ContinuousMap.continuous_const'.comp hz).add (continuous_apply true))))
  have he (n) : S.fixedRecordSourceTuple n hH hf bf = F ∘ X n := by
    funext ω
    have e₀ := S.centeredRecord_eq_initial_add_noise_add_drift (H := H) (t := 0) ⟨le_rfl,hH⟩ n ω hf bf.choose_spec
    have hI : X n ω false z = Real.sqrt (population n) *
        (S.liveMean n ω 0 f - ∫ x, f x ∂M.prior) := by
      change S.centeredRecord n ω 0 f - _ = _
      simpa [birthNoiseAt, completed, birthNoiseSum, z] using
        congrArg (fun a => a - Real.sqrt (population n) * S.birthNoiseAt n f 0 ω) e₀
    have hR : X n ω false + X n ω true = S.fixedRecordPath n hH hf bf ω := add_sub_cancel _ _
    simp only [Function.comp_apply,F,hI,hR,fixedRecordSourceTuple]
    rfl
  simp_rw [he]
  exact isTightMeasureSet_map_continuous_comp _ (fun n => Measurable.of_eval (hm n))
    (isTightMeasureSet_map_coordinates _ X hm ht) hc

theorem measurable_fixedRecordSourceTuple (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Measurable (S.fixedRecordSourceTuple n hH hf bf) := by
  have hI : Measurable (fun ω : Noise M.toSamplerData n => Real.sqrt (population n) *
      (S.liveMean n ω 0 f - ∫ x, f x ∂M.prior)) := by
    apply Measurable.const_mul
    apply Measurable.sub_const
    exact (Finset.measurable_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp measurable_fst)).div_const _
  have hW := S.measurable_fixedInnovationPath n hH hf bf
  exact hI.prodMk ((S.measurable_fixedRecordPath n hH hf bf).prodMk
    (hW.prodMk ((ContinuousMap.continuous_const'.measurable.comp hI).add hW)))

/-- G3.48 for any prescribed finite or countable list, on the same physical run. -/
theorem isTightMeasureSet_fixedRecordSourceTuples {P : Type} (W : WalkFamily M P) {H : ℝ}
    (E : S.Envelope H) (hsel : S.Selects W H) (hH : 0 ≤ H)
    {ι : Type*} [Countable ι] (f : ι → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (fun ω i =>
      S.fixedRecordSourceTuple n hH (hf i) (bf i) ω)) :=
  isTightMeasureSet_map_coordinates (E := FixedRecordSourceTuple H) _ _ (fun n i => S.measurable_fixedRecordSourceTuple n hH (hf i) (bf i))
    (fun i => S.isTightMeasureSet_fixedRecordSourceTuple W E hsel hH (hf i) (bf i))

/-- Tightness of the physical centered record for one fixed bounded Borel test. -/
theorem isTightMeasureSet_fixedRecordPath {P : Type} (W : WalkFamily M P) {H : ℝ}
    (E : S.Envelope H) (hsel : S.Selects W H) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (S.fixedRecordPath n hH hf bf)) :=
  isTightMeasureSet_map_continuous_comp (X := fun n => S.fixedRecordSourceTuple n hH hf bf)
    (f := fun x : FixedRecordSourceTuple H => x.2.1) _ (fun n => S.measurable_fixedRecordSourceTuple n hH hf bf)
    (S.isTightMeasureSet_fixedRecordSourceTuple W E hsel hH hf bf)
    (continuous_fst.comp continuous_snd : Continuous (fun x : FixedRecordSourceTuple H => x.2.1))

end ParticleReview.AdaptiveRule
