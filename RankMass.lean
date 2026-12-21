module

public import RankPresentation
public import PriorMass
public import RefreshRank

/-! # Target masses and record centering under likelihood rank preservation

The target rank is computed from the target prior and likelihood. No inverse
of the encoding, density or continuity of the target likelihood is required. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling.RankPresentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : RankPresentation S E)

/-- Prior mass at least as likely as the specified point. -/
def mass (y : E) : ℝ := P.prior.real {z | P.likelihood y ≤ P.likelihood z}

theorem measurable_mass : Measurable P.mass := by
  have hs : MeasurableSet {p : E × E | P.likelihood p.1 ≤ P.likelihood p.2} :=
    measurableSet_le (P.measurable_likelihood.comp measurable_fst)
      (P.measurable_likelihood.comp measurable_snd)
  exact (measurable_measure_prodMk_left (ν := P.prior) hs).ennreal_toReal

@[simp] theorem mass_encode (x : Point d) : P.mass (P.encode x) = M.mass x := by
  have h := measurableSet_le (measurable_const (a := P.likelihood (P.encode x)))
    P.measurable_likelihood
  unfold mass Measure.real prior Model.mass
  rw [Measure.map_apply P.measurable_encode h]
  congr 2
  ext y
  change P.likelihood (P.encode x) ≤ P.likelihood (P.encode y) ↔ M.V y ≤ M.V x
  rw [← not_lt, P.order, M.mass_lt_iff_potential_lt, not_lt]

theorem map_mass : P.prior.map P.mass = volume.restrict (Ioo (0:ℝ) 1) := by
  rw [prior, Measure.map_map P.measurable_mass P.measurable_encode,
    show P.mass ∘ P.encode = M.mass from funext P.mass_encode, M.map_mass]

/-- A likelihood plateau of positive prior probability would violate the rank hypothesis. -/
theorem likelihood_level_null (c : ℝ) : P.prior {y | P.likelihood y = c} = 0 := by
  let a := P.prior.real {z | c ≤ P.likelihood z}
  have hz : P.prior.map P.mass {a} = 0 := by
    rw [P.map_mass]
    exact measure_singleton _
  rw [Measure.map_apply P.measurable_mass (measurableSet_singleton _)] at hz
  refine measure_mono_null (fun y hy => ?_) hz
  change P.likelihood y = c at hy
  change P.mass y = a
  rw [mass, hy]

def fluidRecordMean (t : ℝ) (f : E → ℝ) : ℝ :=
  ∫ y, (if 0 < P.mass y then min (Real.exp t) (P.mass y)⁻¹ else Real.exp t) * f y ∂P.prior

theorem fluidRecordMean_eq (t : ℝ) {f : E → ℝ} (hf : Measurable f) :
    P.fluidRecordMean t f = NestedSampling.fluidRecordMean M t (f ∘ P.encode) := by
  unfold fluidRecordMean prior NestedSampling.fluidRecordMean
  rw [integral_map P.measurable_encode.aemeasurable]
  · simp only [P.mass_encode, Function.comp_apply]
  · exact ((Measurable.ite (measurableSet_lt measurable_const P.measurable_mass)
      (measurable_const.min P.measurable_mass.inv) measurable_const).mul hf).aestronglyMeasurable

/-- The initial sample and every completed birth each have weight 1/N.
The next birth receives its fractional weight only. -/
def recordAt (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f : E → ℝ) : ℝ :=
  let k := completed n t
  let θ := population n * t - k
  let u := (∑ i, f (P.live n ω 0 i)) / population n +
    (∑ j ∈ Finset.range k, f (P.birth n ω (j+1))) / population n
  if θ = 0 then u else u + θ * f (P.birth n ω (k+1)) / population n

theorem recordAt_eq (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f : E → ℝ) :
    P.recordAt n ω t f = S.recordAt n ω t (f ∘ P.encode) := rfl

def centeredRecord (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f : E → ℝ) : ℝ :=
  Real.sqrt (population n) * (P.recordAt n ω t f - P.fluidRecordMean t f)

theorem centeredRecord_eq (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ)
    {f : E → ℝ} (hf : Measurable f) :
    P.centeredRecord n ω t f = S.centeredRecord n ω t (f ∘ P.encode) := by
  rw [centeredRecord, P.fluidRecordMean_eq t hf, P.recordAt_eq]
  rfl

end NestedSampling.RankPresentation
