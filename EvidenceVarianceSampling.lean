module

public import EvidenceBirthSampling
public import EvidenceInitialSampling

/-! # Sampling error of the scalar C1 variance at fixed calibration -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling.EvidenceAuxiliary
variable {d m J K : ℕ} {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

abbrev BirthSample (d J K : ℕ) (Ω : Type*) := Fin J → ℝ × BirthSeed d K Ω × BirthSeed d K Ω

abbrev SamplingRow (M : Model d) (n J K : ℕ) (Ω : Type*) :=
  (Noise M.toSamplerData n × InitialStreams n K Ω) × BirthSample d J K Ω

abbrev samplingRowLaw (M : Model d) (n : ℕ) (H : ℝ) (J K : ℕ) (ν : Measure Ω) :=
  ((runLaw M.toSamplerData n).prod (initialStreamLaw n K ν)).prod (birthLaw M H J K ν)

/-- The two empirical terms in (52) and (54) share the fit and use disjoint
simulation streams. All initial positions come from the original row. -/
def sampledVariance (M : Model d) (X : Fin m → Point d) (n : ℕ) (H : ℝ) (J K : ℕ)
    (W : (ℝ × Point d) × Ω → ℝ) (p : SamplingRow M n J K Ω) : ℝ :=
  initialEstimate M n K (fun y => W ((0,y.1),y.2)) p.1 + birthEstimate M X H J K W p.2

theorem measurable_sampledVariance (M : Model d) (n : ℕ) (H : ℝ) (J K : ℕ)
    {X : A → Fin m → Point d} {W : A → (ℝ × Point d) × Ω → ℝ}
    {p : A → SamplingRow M n J K Ω} (hX : Measurable X)
    (hW : Measurable (Function.uncurry W)) (hp : Measurable p) :
    Measurable (fun y => sampledVariance M (X y) n H J K (W y) (p y)) := by
  have h0 : Measurable (Function.uncurry (fun y (q : Point d × Ω) => W y ((0,q.1),q.2))) :=
    hW.comp (measurable_fst.prodMk ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)))
  exact (measurable_initialEstimate M n K h0 hp.fst).add (measurable_birthEstimate M H J K hX hW hp.snd)

/-- Conditional C1 (67–69). Both Monte Carlo probabilities are controlled
uniformly in fitting data. The deterministic inner bias uses the same K in both terms. -/
theorem sampledVariance_tail_le (M : Model d) (X : Fin m → Point d)
    (hpos : ∀ a : ℝ, 0 < a → 0 < fittedMass M X a) (n : ℕ) {H : ℝ} (hH : 0 < H)
    (hJ : 0 < J) (hK : 0 < K) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {W : (ℝ × Point d) × Ω → ℝ} (hW : Measurable W) {B : ℝ} (hB : ∀ p, |W p| ≤ B)
    (hmean : ∀ s ∈ Icc 0 H, ∀ x, (∫ z, W ((s,x),z) ∂ν) =
      curveEvidenceResponse M (fun u => fittedMass M X (r u)) s H x) {t : ℝ} (ht : 0 < t) :
    (samplingRowLaw M n H J K ν)
      {p | 2*t + (1+H)*B^2/K ≤ |sampledVariance M X n H J K W p - calibratedEvidenceVariance M H X|} ≤
      ENNReal.ofReal (40*B^4/(n+2)/t^2) + ENNReal.ofReal (H^2*B^4/J/t^2) := by
  let W₀ (p : Point d × Ω) := W ((0,p.1),p.2)
  have hm : Measurable W₀ := hW.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hb (p : Point d × Ω) : |W₀ p| ≤ B := hB _
  let I := initialEstimate M n K W₀
  let Y := birthEstimate M X H J K W
  let i := initialNoisyVariance M K ν W₀
  let b := ∫ y, Y y ∂birthLaw M H J K ν
  have hi := initialEstimate_bias_le M hK ν hm hb (hmean 0 ⟨le_rfl,hH.le⟩)
  have hw := birthEstimate_bias_le M X hpos hH hJ hK ν hW hB hmean
  have hbi := initialEstimate_tail_le M n hK ν hm hb ht
  have hbw := birthEstimate_tail_le M X hH hJ hK ν hW hB ht
  have hprob := birthLaw_probability M hH J K ν
  have hmI : Measurable I := measurable_initialEstimate M n K
    (W := fun _ => W₀) (hm.comp measurable_snd) measurable_id
  have hmY : Measurable Y := measurable_birthEstimate M H J K (X := fun _ => X) (W := fun _ => W)
    measurable_const (hW.comp measurable_snd) measurable_id
  let EI := {q | t ≤ |I q - i|}
  let EW := {q | t ≤ |Y q - b|}
  have ei : MeasurableSet EI := measurableSet_le measurable_const (continuous_abs.measurable.comp (hmI.sub_const i))
  have ew : MeasurableSet EW := measurableSet_le measurable_const (continuous_abs.measurable.comp (hmY.sub_const b))
  have hfit : |i + b - calibratedEvidenceVariance M H X| ≤ (1+H)*B^2/K := by
    rw [calibratedEvidenceVariance, fittedEvidenceVarianceTarget, add_sub_add_comm]
    exact (abs_add_le ..).trans ((add_le_add hi hw).trans_eq (by ring))
  have hsub : {p | 2*t + (1+H)*B^2/K ≤ |sampledVariance M X n H J K W p - calibratedEvidenceVariance M H X|}
      ⊆ (Prod.fst ⁻¹' EI) ∪ (Prod.snd ⁻¹' EW) := by
    intro p hp
    by_contra h
    have hx : |I p.1-i| < t := lt_of_not_ge fun hx => h (Or.inl hx)
    have hy : |Y p.2-b| < t := lt_of_not_ge fun hy => h (Or.inr hy)
    have he : |I p.1 + Y p.2 - (i+b)| < t+t := by
      rw [add_sub_add_comm]
      exact (abs_add_le ..).trans_lt (add_lt_add hx hy)
    exact (not_lt_of_ge hp) ((abs_sub_le (I p.1+Y p.2) (i+b) _).trans_lt (by linarith only [he,hfit]))
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [measurePreserving_fst.measure_preimage ei.nullMeasurableSet,
    measurePreserving_snd.measure_preimage ew.nullMeasurableSet]
  exact add_le_add hbi hbw

end NestedSampling.EvidenceAuxiliary
