module

public import ParticleBatchPolygonDrift
public import FixedPathProducts

/-! # Tightness of finite vectors of two-death record polygons

The fixed-record part of G3.48 on [0,H], including H = 0. Drift and
paired innovations are dependent paths on the same physical row. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- The centered record polygon for one fixed bounded Borel mark. -/
theorem isTightMeasureSet_fixedRecordPath (hrev : S.Reversible) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M n).map (fixedRecordPath S n (H := H) f)) := by
  let : ∀ n, MeasurableSpace (Noise M n) := fun n => inferInstance
  obtain ⟨B,hb⟩ := bf
  obtain ⟨g,hg,bg,he⟩ := exists_unit_mark hf hb
  let T := C(ClockInterval H, ℝ)
  let X (n : ℕ) (ω : Noise M n) : Bool → T
    | false => driftPath S n g ω
    | true => fixedInnovationPath S n g ω
  have hm n b : Measurable fun ω => X n ω b := by
    cases b
    · exact measurable_driftPath S n hg
    · exact measurable_fixedInnovationPath S n hg
  have ht (b) : IsTightMeasureSet (range fun n => (runLaw M n).map (fun ω => X n ω b)) := by
    cases b
    · exact isTightMeasureSet_driftPath_unit S hrev hH hg bg
    · exact isTightMeasureSet_fixedInnovationPath S hH hg bg
  let F (x : Bool → T) := B • (x false + x true)
  have hc : Continuous F := by unfold F T; fun_prop
  have h n : fixedRecordPath S n (H := H) f = F ∘ X n := by
    rw [he,fixedRecordPath_const_mul]
    funext ω
    exact congrArg (fun z : T => B • z) (sub_add_cancel _ _).symm
  simp_rw [h]
  exact isTightMeasureSet_map_continuous_comp (runLaw M) (fun n => Measurable.of_eval (hm n))
    (isTightMeasureSet_map_coordinates (runLaw M) X hm ht) hc

/-- Joint tightness on continuous vector paths, with the uniform norm. -/
theorem isTightMeasureSet_recordVector (hrev : S.Reversible) (hH : 0 ≤ H)
    {a : ℕ} (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M n).map (fun ω =>
      ContinuousMap.pi (fun i => fixedRecordPath S n (H := H) (f i) ω))) := by
  let : ∀ n, MeasurableSpace (Noise M n) := fun n => inferInstance
  let X n (ω : Noise M n) i := fixedRecordPath S n (H := H) (f i) ω
  have hm n i : Measurable fun ω => X n ω i := measurable_fixedRecordPath S n (hf i)
  exact isTightMeasureSet_map_continuous_comp (runLaw M) (X := X)
    (f := (ContinuousMap.pi : (Fin a → C(ClockInterval H, ℝ)) → LimitPaths H (Fin a)))
    (fun n => Measurable.of_eval (hm n))
    (isTightMeasureSet_map_coordinates (runLaw M) X hm
      (fun i => isTightMeasureSet_fixedRecordPath S hrev hH (hf i) (bf i)))
    continuous_pi_fixedPaths

end ParticleReview.Batch
