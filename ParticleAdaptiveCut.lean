module

public import ParticleAdaptiveDrivingTightness
public import MovingCutTimeModulus
public import FluidTrim

/-! # Fixed records and strict moving cuts on an adaptive row

Each observation uses the same interpolated historical record. At a moving
cut the deterministic centring is the live law by strict trimming. The
physical order statistic does not enter this definition. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d}

/-- One bounded Borel mark, observed either on the whole history or
strictly below the deterministic mass at the observation time. -/
structure RecordCutTest (d : ℕ) where
  mark : Point d → ℝ
  measurable : Measurable mark
  bounded : ∃ B : ℝ, ∀ x, |mark x| ≤ B
  moving : Bool

namespace RecordCutTest
variable (f : RecordCutTest d) (M : Model d)

def test (t : ℝ) : Point d → ℝ :=
  if f.moving then cutTest M (r t) f.mark else f.mark

theorem test_measurable (t : ℝ) : Measurable (f.test M t) := by
  unfold test
  split
  · exact (movingCut_test_bound M f.measurable f.bounded.choose_spec _).1
  · exact f.measurable

theorem test_bound (t : ℝ) : ∀ x, |f.test M t x| ≤ f.bounded.choose := by
  unfold test
  split
  · exact (movingCut_test_bound M f.measurable f.bounded.choose_spec _).2
  · exact f.bounded.choose_spec

theorem test_bounded (t : ℝ) : ∃ B : ℝ, ∀ x, |f.test M t x| ≤ B :=
  ⟨_, f.test_bound M t⟩

theorem fluidMean (t : ℝ) : fluidRecordMean M t (f.test M t) =
    if f.moving then fluidLiveMean M t f.mark else fluidRecordMean M t f.mark := by
  unfold test
  split
  · exact fluidRecordMean_cutTest M t _
  · rfl

end RecordCutTest

namespace AdaptiveRule
variable (S : AdaptiveRule M) (F : Fin a → RecordCutTest d)

/-- The raw vector in G5.24–32. All entries use the same run. -/
def recordCutValue (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (i : Fin a) : ℝ :=
  S.centeredRecord n ω t ((F i).test M t)

theorem measurable_recordCutValue (n : ℕ) (t : ℝ) (i : Fin a) :
    Measurable (fun ω => S.recordCutValue F n ω t i) :=
  S.measurable_centeredRecord_param n measurable_id measurable_const
    (f := fun _ => (F i).test M t) (((F i).test_measurable M t).comp measurable_snd)

theorem recordCut_raw_bound (n : ℕ) (H : ℝ) (i : Fin a) :
    ∃ B : ℝ, ∀ ω (t : ClockInterval H), |S.recordCutValue F n ω t i| ≤ B := by
  refine ⟨2 * Real.sqrt (population n) * (1+H) * (F i).bounded.choose, fun ω t => ?_⟩
  apply (S.abs_centeredRecord_le n ω t.2.1 ((F i).test_measurable M t)
    ((F i).test_bound M t)).trans
  have hB := (abs_nonneg _).trans ((F i).bounded.choose_spec 0)
  gcongr
  exact t.2.2

end AdaptiveRule
end ParticleReview
