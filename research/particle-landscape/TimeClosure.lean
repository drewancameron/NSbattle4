import ParticleExtensions

/-! # Time inference beyond compact positive mesh ratios

This file keeps the original six propositions in a separate namespace.
Each proof below is a direct call through ParticleExtensions. Lean checks
the original definitions against the library by definitional equality.
-/

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ParticleReview.Shrinking.TimeClosureCheck
variable {d : ℕ} (M : Model d) (x : Point d) (δ t : ℕ → ℝ)

def Crossing : Prop :=
  ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)

def Regime : Prop :=
  (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ Crossing M δ t ∧ 4*M.b ≤ (d:ℝ)

theorem compact_upper (h : Regime M δ t) {a b : ℝ} (ha : 0 < a)
    (hab : ∀ᶠ n in atTop, population n * δ n ∈ Icc a b) :
    TendstoInDistribution (meshTimeUpper M δ t) atTop id (runLaw M.toSamplerData) unitDraw :=
  mesh_time_upper_compact M h.1 h.2.2.1 h.2.2.2 ha hab

theorem compact_fit (h : Regime M δ t) {a b : ℝ} (ha : 0 < a)
    (hab : ∀ᶠ n in atTop, population n * δ n ∈ Icc a b) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ meshTimeFitError M δ t n ω})
      atTop (𝓝 0) :=
  mesh_time_fit_compact M h.1 h.2.2.1 h.2.2.2 ha hab ε he

def rankLaw (u : Ioi (0:ℝ)) : Measure ℝ :=
  (meshRankLaw M u.property (peakExponent_pos M) : Measure ℝ)

instance (u : Ioi (0:ℝ)) : IsProbabilityMeasure (rankLaw M u) := by
  unfold rankLaw
  infer_instance

/-- The small-mass endpoint of the deterministic table. -/
def SmallRank : Prop :=
  M.V x = 0 → ∀ u : ℕ → Ioi (0:ℝ), Tendsto (fun n => (u n).val) atTop (𝓝 0) →
    TendstoInDistribution (fun n y => (1 + max 0 (Real.log (1/(u n).val)))^(peakExponent M) * y)
      atTop id (fun n => rankLaw M (u n)) (finePowerLaw (fineRate_pos M x) 1 (peakExponent M))

/-- The large-mass endpoint. The independent Gaussian noise is absent
from the rank law even when d = 4b. -/
def LargeRank : Prop :=
  M.V x = 0 → 4*M.b ≤ (d:ℝ) → ∀ u : ℕ → Ioi (0:ℝ),
    Tendsto (fun n => (u n).val) atTop atTop →
    let p := peakExponent M
    let X := fun n y => (u n).val^((1:ℝ)/2-p) * (y - (u n).val^p / (p+1))
    let P := fun n => rankLaw M (u n)
    let Q := gaussianReal 0 (rareCoefficient M x * timeBandStepConstant p).toNNReal
    TendstoInDistribution X atTop id P Q ∧ TimeMoments P X Q id

/-- Retain the full finite-population coefficient, including below the mesh. -/
def parameter (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ × ℝ × ℝ :=
  (Real.log (timeFitMass M δ n ω).val, Real.log (timePilot M δ n ω),
    (population n)^(peakExponent M) / Real.sqrt (population n) *
      Real.sqrt (timeFitEvidence M δ n ω))

def upper (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (meshFitLaw M (parameter M δ n ω) : Measure ℝ).real
    (Ioi ((population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω)))

/-- Simultaneous upper-tail approximation in outer probability. -/
def MovingLaw : Prop :=
  Regime M δ t → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ y : ℝ,
      ε ≤ |(meshFitLaw M (parameter M δ n ω) : Measure ℝ).real (Ioi y) -
        (runLaw M.toSamplerData n).real {w |
          y < (population n)^peakExponent M * (t n - firstHitTime M (δ n) n w)}|})
      atTop (𝓝 0)

/-- A single pivot for all deterministic shrinking schedules in d ≥ 4b. -/
def AllRates : Prop :=
  Regime M δ t →
    TendstoInDistribution (upper M δ t) atTop id (runLaw M.toSamplerData) unitDraw

/-- Actual moments require the positive lower mesh bound in this target.
The bias comparison uses the finer scale for diverging ratios. -/
def AboveMoments : Prop :=
  Regime M δ t → ∀ a : ℝ, 0 < a → (∀ᶠ n in atTop, a ≤ population n * δ n) →
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => runLaw M.toSamplerData n {ω |
        let K := firstHitTime M (δ n) n
        let P := runLaw M.toSamplerData n
        let p := peakExponent M
        let s := (population n)^p
        let b := meshFitBias M δ n ω - s * (t n - ∫ w, K w ∂P)
        ε ≤ max ((max 1 (population n * δ n))^((1:ℝ)/2-p) * |b|)
          |(meshFitVariance M δ n ω / s^2) / variance K P - 1|}) atTop (𝓝 0)

/-- Uniform approximation by the finite cubes on compact mass sets.
The target includes a supremum over all real thresholds. -/
def CubeTails : Prop :=
  M.V x = 0 → 4*M.b ≤ (d:ℝ) →
    ∀ ν : ∀ j : ℕ, ProbabilityMeasure (Fin (meshSize j) → Icc (0:ℝ) 1),
    (∀ j, MeshGridMoments M x (peakExponent M) (meshWidth j) (ν j)) →
    ∀ K : Set (Ioi (0:ℝ)), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in atTop, ∀ u ∈ K, ∀ y : ℝ,
      |(ν j : Measure _).real {w | y < meshCubeGrid (peakExponent M)
        (meshWidth j) (meshSize j) u.val w} - (rankLaw M u).real (Ioi y)| < ε

/-- Using the population-dependent Gaussian coefficient preserves
measurability on every row, even at a zero pilot or a zero G3 fit. -/
theorem measurable_upper (hdim : 4*M.b ≤ (d:ℝ)) (n : ℕ) :
    Measurable (upper M δ t n) := by
  have hx := ((measurable_firstHitTime M (δ n) n).const_sub (t n)).const_mul
    ((population n)^peakExponent M)
  have hm := (measurable_timeFitMass M δ n).subtype_val.log
  have hc := (measurable_timePilot M δ n).log
  have hv := (measurable_timeFitEvidence M δ n).sqrt.const_mul
    ((population n)^peakExponent M / Real.sqrt (population n))
  have hz : Measurable (parameter M δ n) := hm.prodMk (hc.prodMk hv)
  have h := (meshTimeUpper_continuous M hdim).measurable.comp (hx.prodMk hz)
  exact h

#print axioms measurable_upper
#print axioms compact_upper
#print axioms compact_fit
/- The original targets above and their library proofs are independent declarations. -/
theorem smallRank : SmallRank M x := TimeClosure.small_rank M x
theorem largeRank : LargeRank M x := TimeClosure.large_rank M x
theorem movingLaw : MovingLaw M δ t := TimeClosure.moving_law M δ t
theorem allRates : AllRates M δ t := TimeClosure.all_rates M δ t
theorem aboveMoments : AboveMoments M δ t := TimeClosure.above_moments M δ t
theorem cubeTails : CubeTails M x := TimeClosure.cube_tails M x

#print axioms smallRank
#print axioms largeRank
#print axioms movingLaw
#print axioms allRates
#print axioms aboveMoments
#print axioms cubeTails

end ParticleReview.Shrinking.TimeClosureCheck
