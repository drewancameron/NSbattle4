module

public import DriftPathTightness
public import TimeMomentTightness
public import InnovationTimeMoment
public import FixedPathProducts
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Joint tightness of the actual fixed-test paths (G3.47–48) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

def fixedRecordPath (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) : C(ClockInterval H, ℝ) :=
  ⟨fun t => centeredRecord M n ω t f, continuous_centeredRecord_bounded M n ω hH hf bf.choose_spec⟩

theorem measurable_fixedRecordPath (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Measurable (fixedRecordPath M n hH hf bf) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ =>
    measurable_centeredRecord_param M n measurable_id measurable_const
      (f := fun _ => f) (hf.comp measurable_snd)

def fixedInnovationPath (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) : C(ClockInterval H, ℝ) :=
  fixedRecordPath M n hH hf bf ω - driftPath M n hH hf bf.choose_spec ω

@[simp] theorem fixedInnovationPath_apply (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    fixedInnovationPath M n hH hf bf ω t = scaledBirthInnovation M.toSamplerData n false f ω t := by
  change centeredRecord M n ω t f - (centeredRecord M n ω t f - _) = _
  exact sub_sub_cancel _ _

theorem measurable_fixedInnovationPath (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Measurable (fixedInnovationPath M n hH hf bf) :=
  (measurable_fixedRecordPath M n hH hf bf).sub (measurable_driftPath M n hH hf bf.choose_spec)

theorem isTightMeasureSet_fixedInnovationPath (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (fixedInnovationPath M n hH hf bf)) := by
  refine isTightMeasureSet_of_fourth_increments hH _ _ (fun n => measurable_fixedInnovationPath M n hH hf bf)
    ?_ (B := 64 * bf.choose^4) ?_ ?_
  · intro n ω
    simp [scaledBirthInnovation, birthNoiseAt, completed, birthNoiseSum]
  · positivity
  · intro n s t
    simp only [fixedInnovationPath_apply]
    exact ⟨integrable_scaledBirthInnovation_sub_pow_four _ n hf bf.choose_spec s.2.1 t.2.1,
      integral_scaledBirthInnovation_sub_pow_four_le _ n hf bf.choose_spec s.2.1 t.2.1⟩

abbrev FixedRecordSourceTuple (H : ℝ) :=
  ℝ × C(ClockInterval H, ℝ) × C(ClockInterval H, ℝ) × C(ClockInterval H, ℝ)

/-- Initialization, centered record, interpolated birth innovation, and their
source (initialization plus innovation), in the order of G3.48. -/
def fixedRecordSourceTuple (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) : FixedRecordSourceTuple H :=
  let I := Real.sqrt (population n) * (liveMean M.toSamplerData n ω 0 f - ∫ x, f x ∂M.prior)
  let W := fixedInnovationPath M n hH hf bf ω
  (I, fixedRecordPath M n hH hf bf ω, W, ContinuousMap.const _ I + W)

/-- The last path in G3.48 is the source of G3.4, with the same initialization
and the fractional birth in the current cell. -/
theorem fixedRecordSourceTuple_source_apply (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    (fixedRecordSourceTuple M n hH hf bf ω).2.2.2 t = interpolatedSource M.toSamplerData n f ω t := by
  change _ + fixedInnovationPath M n hH hf bf ω t = _
  rw [fixedInnovationPath_apply]
  rfl

theorem isTightMeasureSet_fixedRecordSourceTuple (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (fixedRecordSourceTuple M n hH hf bf)) := by
  let T := C(ClockInterval H, ℝ)
  let X (n : ℕ) (ω : Noise M.toSamplerData n) : Bool → T
    | false => driftPath M n hH hf bf.choose_spec ω
    | true => fixedInnovationPath M n hH hf bf ω
  have hm (n) (b) : Measurable fun ω => X n ω b := by
    cases b
    · exact measurable_driftPath M n hH hf bf.choose_spec
    · exact measurable_fixedInnovationPath M n hH hf bf
  have ht : ∀ b, IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (fun ω => X n ω b)) := by
    intro b
    cases b
    · exact isTightMeasureSet_driftPath M hH hf bf.choose_spec
    · exact isTightMeasureSet_fixedInnovationPath M hH hf bf
  let z : ClockInterval H := ⟨0, le_rfl, hH⟩
  let F (x : Bool → T) : FixedRecordSourceTuple H :=
    (x false z, x false + x true, x true, ContinuousMap.const _ (x false z) + x true)
  have hz : Continuous (fun x : Bool → T => x false z) := (continuous_eval_const z).comp (continuous_apply false)
  have hc : Continuous F := hz.prodMk (((continuous_apply false).add (continuous_apply true)).prodMk
    ((continuous_apply true).prodMk ((ContinuousMap.continuous_const'.comp hz).add (continuous_apply true))))
  have he (n) : fixedRecordSourceTuple M n hH hf bf = F ∘ X n := by
    funext ω
    have e₀ := centeredRecord_eq_initial_add_noise_add_drift M (H := H) (t := 0) ⟨le_rfl,hH⟩ n ω hf bf.choose_spec
    have hI : X n ω false z = Real.sqrt (population n) *
        (liveMean M.toSamplerData n ω 0 f - ∫ x, f x ∂M.prior) := by
      change centeredRecord M n ω 0 f - _ = _
      simpa [birthNoiseAt, completed, birthNoiseSum, z] using
        congrArg (fun a => a - Real.sqrt (population n) * birthNoiseAt M.toSamplerData n f 0 ω) e₀
    have hR : X n ω false + X n ω true = fixedRecordPath M n hH hf bf ω := add_sub_cancel _ _
    simp only [Function.comp_apply,F,hI,hR,fixedRecordSourceTuple]
    rfl
  simp_rw [he]
  exact isTightMeasureSet_map_continuous_comp _ (fun n => Measurable.of_eval (hm n))
    (isTightMeasureSet_map_coordinates _ X hm ht) hc

theorem measurable_fixedRecordSourceTuple (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Measurable (fixedRecordSourceTuple M n hH hf bf) := by
  have hI : Measurable (fun ω : Noise M.toSamplerData n => Real.sqrt (population n) *
      (liveMean M.toSamplerData n ω 0 f - ∫ x, f x ∂M.prior)) := by
    apply Measurable.const_mul
    apply Measurable.sub_const
    exact (Finset.measurable_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp measurable_fst)).div_const _
  have hW := measurable_fixedInnovationPath M n hH hf bf
  exact hI.prodMk ((measurable_fixedRecordPath M n hH hf bf).prodMk
    (hW.prodMk ((ContinuousMap.continuous_const'.measurable.comp hI).add hW)))

/-- G3.48 for any prescribed finite or countable list, on the same physical run. -/
theorem isTightMeasureSet_fixedRecordSourceTuples (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {ι : Type*} [Countable ι] (f : ι → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (fun ω i =>
      fixedRecordSourceTuple M n hH (hf i) (bf i) ω)) :=
  isTightMeasureSet_map_coordinates (E := FixedRecordSourceTuple H) _ _ (fun n i => measurable_fixedRecordSourceTuple M n hH (hf i) (bf i))
    (fun i => isTightMeasureSet_fixedRecordSourceTuple M hH (hf i) (bf i))

end NestedSampling
