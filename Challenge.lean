module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Joint central limit theorem for nested sampling

The theorem to review is `NestedSampling.generalJointCLT`. This file fixes the
physical sampler, the path spaces and the covariance before stating the target.
The only unfinished proof is the joint theorem itself.

* `SamplerData` defines the general Borel particle system. `Model.toSamplerData`
  specializes it to the smooth prior and likelihood of the theorem.
* `deadSum`, `liveRemainder`, `stopTime`, and `reportedEvidence` define the
  statistic reported by the algorithm. The positive-tolerance stop is proved finite.
* `Tests`, `centre`, and `limitCov` fix the coordinates and their joint limit.
* `J1Weak` uses one time change for the vector. `UniformWeak` describes the polygon.
* `observation`, `withEvidence`, and `StoppedEvidenceCLT` specify the raw
  data, the joint evidence processes, and the law at the first strict crossing.

The project builds with `lake build`. The Comparator configuration names
`Solution` as the future proof module and has no definition holes.
-/

@[expose] public section

/-! ## The labelled particle system and reported evidence -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace NestedSampling

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The general particle system only needs Borel data. The density may vanish. -/
structure SamplerData (d : ℕ) where
  dim : 1 ≤ d
  p : Point d → ℝ
  p_measurable : Measurable p
  p_nonneg : ∀ x, 0 ≤ p x
  normalized : (∫⁻ x, ENNReal.ofReal (p x) ∂volume) = 1
  likelihood : Point d → ℝ
  likelihood_measurable : Measurable likelihood
  likelihood_nonneg : ∀ x, 0 ≤ likelihood x
  S : Matrix (Fin d) (Fin d) ℝ
  S_pos : S.PosDef
  T : ℕ
  T_pos : 0 < T

/-- Smooth model in the parameter range of the joint theorem. -/
structure Model (d : ℕ) where
  dim : 2 ≤ d
  p : Point d → ℝ
  p_smooth : ContDiff ℝ 2 p
  p_pos : ∀ x, 0 < p x
  normalized : (∫⁻ x, ENNReal.ofReal (p x) ∂volume) = 1
  moment : Integrable (fun x => ‖x‖ ^ 2 * p x) volume
  V : Point d → ℝ
  V_smooth : ContDiff ℝ 3 V
  V_nonneg : ∀ x, 0 ≤ V x
  minimum_zero : ∃ x, V x = 0
  hessian : ∃ c : ℝ, 0 < c ∧ ∀ x w : Point d,
    c * ‖w‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ V) x w) w
  b : ℝ
  b_pos : 0 < b
  S : Matrix (Fin d) (Fin d) ℝ
  S_pos : S.PosDef
  T : ℕ
  T_pos : 0 < T

variable {d : ℕ}

def SamplerData.prior (M : SamplerData d) : Measure (Point d) :=
  volume.withDensity (fun x => ENNReal.ofReal (M.p x))

instance (M : SamplerData d) : IsProbabilityMeasure M.prior where
  measure_univ := by simpa [SamplerData.prior, withDensity_apply _ MeasurableSet.univ] using M.normalized

def SamplerData.proposal (M : SamplerData d) : Measure (Point d) :=
  multivariateGaussian 0 M.S

def Model.likelihood (M : Model d) (x : Point d) : ℝ :=
  Real.exp (-((M.V x / 2) ^ M.b))

def Model.toSamplerData (M : Model d) : SamplerData d where
  dim := le_trans (by decide) M.dim
  p := M.p
  p_measurable := M.p_smooth.continuous.measurable
  p_nonneg x := (M.p_pos x).le
  normalized := M.normalized
  likelihood := M.likelihood
  likelihood_measurable := by
    unfold Model.likelihood
    have hV := M.V_smooth.continuous.measurable
    fun_prop
  likelihood_nonneg x := (Real.exp_pos _).le
  S := M.S
  S_pos := M.S_pos
  T := M.T
  T_pos := M.T_pos

instance : Coe (Model d) (SamplerData d) := ⟨Model.toSamplerData⟩

abbrev Model.prior (M : Model d) := M.toSamplerData.prior
abbrev Model.proposal (M : Model d) := M.toSamplerData.proposal

def Model.mass (M : Model d) (x : Point d) : ℝ :=
  (M.prior {y | M.V y ≤ M.V x}).toReal

def Model.evidence (M : Model d) : ℝ := ∫ x, M.likelihood x ∂M.prior

abbrev Label (n : ℕ) := Fin (n + 2)
abbrev OrderCode (n : ℕ) := Fin (Fintype.card (Equiv.Perm (Label n)))

/-- A uniform finite code decodes bijectively to a permutation of the labels. -/
def decodeOrder (n : ℕ) : OrderCode n ≃ Equiv.Perm (Label n) :=
  (Fintype.equivFin _).symm

abbrev EventNoise (M : SamplerData d) (n : ℕ) :=
  OrderCode n × Fin (n+1) × (Fin M.T → Point d × ℝ)

abbrev Noise (M : SamplerData d) (n : ℕ) :=
  (Label n → Point d) × (ℕ → EventNoise M n)

def unitDraw : Measure ℝ := volume.restrict (Set.Ioo 0 1)

instance : IsProbabilityMeasure unitDraw where
  measure_univ := by simp [unitDraw, Real.volume_Ioo]

def uniformFinite (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  Measure.uniformOfFinset Finset.univ

instance {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (uniformFinite α) where
  measure_univ := by
    simp [uniformFinite, Measure.uniformOfFinset_apply]
    exact ENNReal.div_self (by exact_mod_cast Fintype.card_ne_zero (α := α)) (by simp)

def eventLaw (M : SamplerData d) (n : ℕ) : Measure (EventNoise M n) :=
  (uniformFinite (OrderCode n)).prod
    ((uniformFinite (Fin (n+1))).prod
      (Measure.pi fun _ : Fin M.T => M.proposal.prod unitDraw))

instance (M : SamplerData d) : IsProbabilityMeasure M.proposal := by
  unfold NestedSampling.SamplerData.proposal
  infer_instance

instance (M : SamplerData d) (n : ℕ) : IsProbabilityMeasure (eventLaw M n) := by
  unfold eventLaw
  infer_instance

def runLaw (M : SamplerData d) (n : ℕ) : Measure (Noise M n) :=
  (Measure.pi fun _ : Label n => M.prior).prod
    (Measure.infinitePi fun _ : ℕ => eventLaw M n)

instance (M : SamplerData d) (n : ℕ) : IsProbabilityMeasure (runLaw M n) := by
  unfold runLaw
  infer_instance

/-- The least permutation index among all indices attaining the minimum. -/
def victim (M : SamplerData d) {n : ℕ} (X : Label n → Point d) (o : OrderCode n) : Label n := by
  classical
  let σ := decodeOrder n o
  let f := fun i => M.likelihood (X (σ i))
  let a := Finset.univ.inf' Finset.univ_nonempty f
  let ties := Finset.univ.filter (fun i => f i = a)
  have h : ties.Nonempty := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, he.symm⟩⟩
  exact σ (ties.min' h)

def attempt (M : SamplerData d) (level : ℝ) (x : Point d) (noise : Point d × ℝ) : Point d :=
  let y := x + noise.1
  if M.likelihood y > level ∧ M.p x > 0 ∧ noise.2 * M.p x < M.p y then y else x

def eventBirth (M : SamplerData d) {n : ℕ} (X : Label n → Point d)
    (e : EventNoise M n) (i : Label n) : Point d :=
  (List.finRange M.T).foldl (fun x k => attempt M (M.likelihood (X i)) x (e.2.2 k))
    (X (i.succAbove e.2.1))

def live (M : SamplerData d) (n : ℕ) (ω : Noise M n) : ℕ → Label n → Point d
  | 0 => ω.1
  | k+1 =>
    let X := live M n ω k
    let e := ω.2 k
    let i := victim M X e.1
    Function.update X i (eventBirth M X e i)

/-- Event indices start at one. Index zero is unused for deletions and births. -/
def deleted (M : SamplerData d) (n : ℕ) (ω : Noise M n) (j : ℕ) : Point d :=
  let X := live M n ω (j-1)
  X (victim M X (ω.2 (j-1)).1)

def birth (M : SamplerData d) (n : ℕ) (ω : Noise M n) (j : ℕ) : Point d :=
  let X := live M n ω (j-1)
  let e := ω.2 (j-1)
  eventBirth M X e (victim M X e.1)

def liveMean (M : SamplerData d) (n : ℕ) (ω : Noise M n) (k : ℕ) (f : Point d → ℝ) : ℝ :=
  (∑ i, f (live M n ω k i)) / (n+2 : ℝ)

def remainingWeight (n k : ℕ) : ℝ := Real.exp (-(k : ℝ) / (n+2 : ℝ))

def eventWeight (n j : ℕ) : ℝ := remainingWeight n (j-1) - remainingWeight n j

def deadSum (M : SamplerData d) (n : ℕ) (ω : Noise M n) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, eventWeight n (i+1) * M.likelihood (deleted M n ω (i+1))

def liveRemainder (M : SamplerData d) (n : ℕ) (ω : Noise M n) (k : ℕ) : ℝ :=
  remainingWeight n k * liveMean M n ω k M.likelihood

def total (M : SamplerData d) (n : ℕ) (ω : Noise M n) (k : ℕ) : ℝ :=
  deadSum M n ω k + liveRemainder M n ω k

def stopExists (M : SamplerData d) (n : ℕ) (ω : Noise M n) (δ : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ liveRemainder M n ω k < δ * deadSum M n ω k

/-- An empty hitting set has stopping time infinity, represented by none. -/
def stopTime (M : SamplerData d) (n : ℕ) (ω : Noise M n) (δ : ℝ) : Option ℕ := by
  classical
  exact if h : stopExists M n ω δ then some (Nat.find h) else none

def reportedEvidence (M : SamplerData d) (n : ℕ) (ω : Noise M n) (δ : ℝ) : Option ℝ :=
  (stopTime M n ω δ).map (total M n ω)

/-- Numeric representative for limit statements with almost surely finite stops. -/
def stopIndex (M : SamplerData d) (n : ℕ) (ω : Noise M n) (δ : ℝ) : ℕ :=
  (stopTime M n ω δ).getD 0

theorem reportedEvidence_of_hit (M : SamplerData d) (n : ℕ) (ω : Noise M n) (δ : ℝ)
    (h : stopExists M n ω δ) :
    reportedEvidence M n ω δ = some (total M n ω (stopIndex M n ω δ)) := by
  classical
  simp [reportedEvidence, stopIndex, stopTime, h]

theorem deadSum_succ (M : SamplerData d) (n : ℕ) (ω : Noise M n) (k : ℕ) :
    deadSum M n ω (k+1) = deadSum M n ω k +
      eventWeight n (k+1) * M.likelihood (deleted M n ω (k+1)) := by
  simp only [deadSum, Finset.sum_range_succ]

theorem total_zero (M : SamplerData d) (n : ℕ) (ω : Noise M n) :
    total M n ω 0 = liveMean M n ω 0 M.likelihood := by
  simp [total, deadSum, liveRemainder, remainingWeight]

theorem stopIndex_spec (M : SamplerData d) (n : ℕ) (ω : Noise M n) (δ : ℝ)
    (h : stopExists M n ω δ) :
    1 ≤ stopIndex M n ω δ ∧
      liveRemainder M n ω (stopIndex M n ω δ) < δ * deadSum M n ω (stopIndex M n ω δ) := by
  classical
  simpa only [stopIndex, stopTime, dite_eq_left h, Option.getD_some] using Nat.find_spec h

theorem stopIndex_le_of_hit (M : SamplerData d) (n : ℕ) (ω : Noise M n) (δ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hlt : liveRemainder M n ω k < δ * deadSum M n ω k) :
    stopIndex M n ω δ ≤ k := by
  classical
  have h : stopExists M n ω δ := ⟨k, hk, hlt⟩
  simpa only [stopIndex, stopTime, dite_eq_left h, Option.getD_some] using Nat.find_min' h ⟨hk, hlt⟩

theorem eventWeight_succ_pos (n k : ℕ) : 0 < eventWeight n (k+1) := by
  simp only [eventWeight, Nat.add_sub_cancel, remainingWeight, sub_pos,
    Real.exp_lt_exp, Nat.cast_add, Nat.cast_one]
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < (n+2 : ℝ))).mpr (by linarith)

theorem stopExists_of_pos (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) {δ : ℝ} (hδ : 0 < δ) :
    stopExists M.toSamplerData n ω δ := by
  have step (k : ℕ) : 0 < eventWeight n (k+1) * M.toSamplerData.likelihood (deleted M.toSamplerData n ω (k+1)) :=
    mul_pos (eventWeight_succ_pos n k) (Real.exp_pos _)
  have mono : Monotone (deadSum M.toSamplerData n ω) := monotone_nat_of_le_succ fun k => by
    rw [deadSum_succ]
    linarith [step k]
  have first : 0 < deadSum M.toSamplerData n ω 1 := by
    simpa [deadSum] using step 0
  have htarget := mul_pos hδ first
  obtain ⟨j, hj⟩ := exists_nat_gt (-(Real.log (δ * deadSum M.toSamplerData n ω 1) * (n+2 : ℝ)))
  let k := j+1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hweight : remainingWeight n k < δ * deadSum M.toSamplerData n ω 1 := by
    unfold remainingWeight
    conv_rhs => rw [← Real.exp_log htarget]
    apply Real.exp_lt_exp.mpr
    apply (div_lt_iff₀ (by positivity : 0 < (n+2 : ℝ))).mpr
    dsimp [k]
    push_cast
    linarith
  have bound (x : Point d) : M.likelihood x ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (by linarith [M.V_nonneg x]) _))
  have havg : liveMean M.toSamplerData n ω k M.likelihood ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (n+2 : ℝ))).mpr
    calc
      _ ≤ ∑ _ : Label n, (1 : ℝ) := Finset.sum_le_sum fun i _ => bound _
      _ = _ := by simp [Label]
  exact ⟨k, hk, calc
    liveRemainder M.toSamplerData n ω k ≤ remainingWeight n k := by
      exact mul_le_of_le_one_right (Real.exp_pos _).le havg
    _ < δ * deadSum M.toSamplerData n ω 1 := hweight
    _ ≤ δ * deadSum M.toSamplerData n ω k := mul_le_mul_of_nonneg_left (mono hk) hδ.le⟩

end NestedSampling

/-! ## Exact quadrature weights and the G5 convention -/

namespace NestedSampling

noncomputable section
open scoped BigOperators

/-- Conversion factor for the G5 quadrature convention at population N = n+2. -/
def widthFactor (n : ℕ) : ℝ := (n+2 : ℝ) * (Real.exp (1 / (n+2 : ℝ)) - 1)

/-- The historical dead sum uses the post-removal volume divided by population. -/
def g5DeadSum {d : ℕ} (M : SamplerData d) (n : ℕ) (ω : Noise M n) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k,
    (remainingWeight n (i+1) / (n+2 : ℝ)) * M.likelihood (deleted M n ω (i+1))

theorem eventWeight_eq_g5 (n j : ℕ) (hj : 1 ≤ j) :
    eventWeight n j = widthFactor n * (remainingWeight n j / (n+2 : ℝ)) := by
  have hN : (n+2 : ℝ) ≠ 0 := by positivity
  have hprev : remainingWeight n (j-1) =
      Real.exp (1 / (n+2 : ℝ)) * remainingWeight n j := by
    unfold remainingWeight
    rw [← Real.exp_add, Nat.cast_sub hj, Nat.cast_one]
    congr 1
    ring
  rw [eventWeight, hprev, widthFactor]
  field_simp

theorem deadSum_eq_g5 {d : ℕ} (M : SamplerData d) (n : ℕ) (ω : Noise M n) (k : ℕ) :
    deadSum M n ω k = widthFactor n * g5DeadSum M n ω k := by
  rw [deadSum, g5DeadSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eventWeight_eq_g5 n (i+1) (by omega), mul_assoc]

theorem sum_eventWeight (n k : ℕ) :
    (∑ i ∈ Finset.range k, eventWeight n (i+1)) = 1 - remainingWeight n k := by
  induction k with
  | zero => simp [remainingWeight]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [eventWeight, Nat.add_sub_cancel]
    ring

end
end NestedSampling

/-! ## Admissible tests, fluid centres and the Gaussian covariance -/

namespace NestedSampling

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

noncomputable section

variable {d m n : ℕ}

def r (t : ℝ) : ℝ := Real.exp (-t)

def cutTest (M : Model d) (a : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  if M.mass x < a then f x else 0

def fluidLiveMean (M : Model d) (t : ℝ) (f : Point d → ℝ) : ℝ :=
  (∫ x, cutTest M (r t) f x ∂M.prior) / r t

def fluidRecordMean (M : Model d) (t : ℝ) (f : Point d → ℝ) : ℝ :=
  ∫ x, (if 0 < M.mass x then min (Real.exp t) (M.mass x)⁻¹ else Real.exp t) * f x ∂M.prior

def deadCentre (M : Model d) (t : ℝ) : ℝ :=
  ∫ x in {x | r t ≤ M.mass x}, M.likelihood x ∂M.prior

def remainderCentre (M : Model d) (t : ℝ) : ℝ :=
  ∫ x, cutTest M (r t) M.likelihood x ∂M.prior

/-- The normalization of Euclidean Hausdorff measure agrees with ordinary
Euclidean volume on affine subspaces of the indicated dimension. -/
def tau (M : Model d) (a : ℝ) (f : Point d → ℝ) : ℝ :=
  ∫ x in {x | M.mass x = a}, f x * (M.p x / ‖gradient M.mass x‖)
    ∂(Measure.euclideanHausdorffMeasure (d - 1))

/-- The proposal increment is translated by the current state. -/
def attemptTest (M : Model d) (a : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∫ e, let y := x + e
       let α := if 0 < M.p x ∧ M.mass y < a then min 1 (M.p y / M.p x) else 0
       α * f y + (1 - α) * f x ∂M.proposal

def replacementTest (M : Model d) (a : ℝ) (f : Point d → ℝ) : Point d → ℝ :=
  (attemptTest M a)^[M.T] f

inductive WordOp
  | cut (a : Set.Icc (0 : ℝ) 1)
  | inflow (a : Set.Icc (0 : ℝ) 1)

def wordTest (M : Model d) (f : Point d → ℝ) : List WordOp → Point d → ℝ
  | [] => f
  | .cut a :: w => cutTest M a (wordTest M f w)
  | .inflow a :: w => cutTest M a (replacementTest M a (wordTest M f w))

structure Tests (M : Model d) (m n : ℕ) where
  base : Fin n → Point d → ℝ
  continuous_base : ∀ i, Continuous (base i)
  bounded_base : ∀ i, ∃ C : ℝ, ∀ x, |base i x| ≤ C
  oneIndex : Fin n
  likelihoodIndex : Fin n
  one_eq : base oneIndex = fun _ => 1
  likelihood_eq : base likelihoodIndex = M.likelihood
  record : Fin m → Point d → ℝ
  record_span : ∀ i, record i ∈ Submodule.span ℝ
    {g | ∃ j w, g = wordTest M (base j) w}

inductive Coord (m n : ℕ)
  | record (i : Fin m)
  | cut (i : Fin n)
  | current | revealed | currentClock | revealedClock
  | live (i : Fin n)
  | evidence
  deriving DecidableEq, Fintype

def centre (M : Model d) (F : Tests M m n) (t : ℝ) : Coord m n → ℝ
  | .record i => fluidRecordMean M t (F.record i)
  | .cut i | .live i => fluidLiveMean M t (F.base i)
  | .current | .revealed => r t
  | .currentClock | .revealedClock => t
  | .evidence => M.evidence

def backwardGenerator (M : Model d) (s : ℝ) (f : Point d → ℝ) : Point d → ℝ :=
  if s = 0 then fun _ => 0 else
    cutTest M (r s) (fun x => replacementTest M (r s) f x - tau M (r s) f)

def timeSimplex (k : ℕ) (s t : ℝ) : Set (Fin k → ℝ) :=
  {u | StrictMono u ∧ ∀ i, s < u i ∧ u i < t}

/-- The earliest generator is the outermost operator in the composition. -/
def orderedResponse (M : Model d) {k : ℕ} (u : Fin k → ℝ) (f : Point d → ℝ) : Point d → ℝ :=
  (List.finRange k).foldr (fun i h => backwardGenerator M (u i) h) f

/-- Integrate at each position against product Lebesgue measure on the ordered simplex. -/
def backwardTerm (M : Model d) (t : ℝ) (f : Point d → ℝ) :
    ℕ → ℝ → Point d → ℝ
  | 0, _ => f
  | k + 1, s => fun x => ∫ u in timeSimplex (k + 1) s t, orderedResponse M u f x

def backward (M : Model d) (s t : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∑' k, backwardTerm M t f k s x

def backwardRegular (M : Model d) (H : ℝ) : Prop :=
  ∀ (f : Point d → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H →
    Measurable (backward M s t f) ∧
    (∃ B : ℝ, ∀ u ∈ Set.Icc s t, ∀ x, |backward M u t f x| ≤ B) ∧
    (∀ (k : ℕ) x, IntegrableOn (fun u => orderedResponse M u f x)
      (timeSimplex (k + 1) s t)) ∧
    (∀ x, Summable (fun k => backwardTerm M t f k s x)) ∧
    TendstoUniformly (fun N x => ∑ k ∈ Finset.range N, backwardTerm M t f k s x)
      (backward M s t f) atTop

def testCov (avg : (Point d → ℝ) → ℝ) (f g : Point d → ℝ) : ℝ :=
  avg (fun x => f x * g x) - avg f * avg g

def xiCov (M : Model d) (t : ℝ) (f : Point d → ℝ) (v : ℝ) (g : Point d → ℝ) : ℝ :=
  testCov (fun h => ∫ x, h x ∂M.prior) (backward M 0 t f) (backward M 0 v g) +
  ∫ s in Set.Ioo 0 (min t v),
    testCov (fluidLiveMean M s) (backward M s t f) (backward M s v g)

def liveProjection (M : Model d) (X : ℝ → (Point d → ℝ) → ℝ)
    (t : ℝ) (f : Point d → ℝ) : ℝ :=
  if t = 0 then X 0 f else
    X t (cutTest M (r t) f) - tau M (r t) f * X t (cutTest M (r t) (fun _ => 1))

def evidenceIntegrand (M : Model d) (X : ℝ → (Point d → ℝ) → ℝ) (s : ℝ) : ℝ :=
  r s * (X s M.likelihood - liveProjection M X s M.likelihood)

/-- Acting on a time/test-indexed linear family implements the projections
of the common Gaussian field, including its integrated evidence coordinate. -/
def projectField (M : Model d) (F : Tests M m n) (X : ℝ → (Point d → ℝ) → ℝ)
    (t : ℝ) : Coord m n → ℝ
  | .record i => X t (F.record i)
  | .cut i => X t (cutTest M (r t) (F.base i))
  | .current | .revealed => -(r t) * X t (cutTest M (r t) (fun _ => 1))
  | .currentClock | .revealedClock => X t (cutTest M (r t) (fun _ => 1))
  | .live i => liveProjection M X t (F.base i)
  | .evidence => r t * X t M.likelihood +
      ∫ s in Set.Ioo 0 t, evidenceIntegrand M X s

/-- Apply both linear observations to the common covariance kernel.
In particular two evidence coordinates include the double time integral. -/
def limitCov (M : Model d) (F : Tests M m n) (t : ℝ) (c : Coord m n)
    (v : ℝ) (c' : Coord m n) : ℝ :=
  projectField M F (fun u f => projectField M F (xiCov M u f) v c') t c

/-- The prior mass coordinate and its regular physical level surfaces. -/
structure massRegular (M : Model d) : Prop where
  measurable : Measurable M.mass
  uniform : M.prior.map M.mass = volume.restrict (Set.Ioo (0 : ℝ) 1)
  reverses_likelihood : ∀ x y : Point d, M.likelihood x < M.likelihood y ↔ M.mass y < M.mass x
  differentiable : ∀ x, M.mass x ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ M.mass x
  gradient_ne_zero : ∀ x, M.mass x ∈ Set.Ioo (0 : ℝ) 1 → gradient M.mass x ≠ 0

/-- Integrability and variance sign are part of the claimed conclusion so that
the totalized Bochner integral and conversion to a nonnegative variance in the
stopped law have their ordinary probabilistic meanings. -/
structure covarianceRegular (M : Model d) (F : Tests M m n) (H : ℝ) : Prop where
  surface : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ f : Point d → ℝ,
    Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    IntegrableOn (fun x => f x * (M.p x / ‖gradient M.mass x‖)) {x | M.mass x = a}
      (Measure.euclideanHausdorffMeasure (d - 1))
  surface_unit : ∀ a ∈ Set.Ioo (0 : ℝ) 1, tau M a (fun _ => 1) = 1
  birth : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ v ∈ Set.Icc (0 : ℝ) H,
    ∀ f g : Point d → ℝ, Measurable f → Measurable g →
    (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
    IntegrableOn (fun s => testCov (fluidLiveMean M s) (backward M s t f) (backward M s v g))
      (Set.Ioo 0 (min t v))
  xi_positive_semidefinite : ∀ (k : ℕ) (t : Fin k → Set.Icc (0 : ℝ) H)
      (f : Fin k → Point d → ℝ) (a : Fin k → ℝ),
    (∀ i, Measurable (f i)) → (∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) →
    0 ≤ ∑ i, ∑ j, a i * a j * xiCov M (t i) (f i) (t j) (f j)
  inner_evidence : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ v ∈ Set.Icc (0 : ℝ) H,
    ∀ f : Point d → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    IntegrableOn (evidenceIntegrand M (xiCov M t f)) (Set.Ioo 0 v)
  outer_evidence : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ v ∈ Set.Icc (0 : ℝ) H,
    ∀ c : Coord m n, IntegrableOn (evidenceIntegrand M
      (fun u f => projectField M F (xiCov M u f) v c)) (Set.Ioo 0 t)
  variance_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ c, 0 ≤ limitCov M F t c t c

end

end NestedSampling

/-! ## Path spaces and weak convergence -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NestedSampling

abbrev ClockInterval (H : ℝ) := Set.Icc (0 : ℝ) H

/-- A vector path on the closed clock interval with right continuity and left limits. -/
structure DPath (H : ℝ) (ι : Type*) where
  val : ClockInterval H → ι → ℝ
  rightContinuous : ∀ t, ContinuousWithinAt val (Ici t) t
  leftLimit : ∀ t, ∃ a, Tendsto val (𝓝[<] t) (𝓝 a)

/-- Uniform time displacement and uniform vector discrepancy, using one time
change for every coordinate. On a finite product its uniformity is the
uniformity of the maximum norm. -/
def J1Sequence {H : ℝ} {ι : Type*} (w : ℕ → DPath H ι) (v : DPath H ι) : Prop :=
  ∃ clockChange : ℕ → (ClockInterval H ≃o ClockInterval H),
    TendstoUniformly (fun n t => ((clockChange n t : ClockInterval H) : ℝ))
      (fun t => (t : ℝ)) atTop ∧
    TendstoUniformly (fun n t => (w n).val (clockChange n t)) v.val atTop

/-- Sequentially open sets for vector J1 generate the J1 topology.
Order isomorphisms of real intervals are increasing homeomorphisms. -/
instance {H : ℝ} {ι : Type*} : TopologicalSpace (DPath H ι) :=
  TopologicalSpace.generateFrom {s | ∀ (w : ℕ → DPath H ι) (v : DPath H ι),
    J1Sequence w v → v ∈ s → ∀ᶠ n in atTop, w n ∈ s}

/-- A common sequence of admissible time changes witnesses convergence
in the topology used for the raw path law. -/
theorem J1Sequence.tendsto {H : ℝ} {ι : Type*} {w : ℕ → DPath H ι}
    {v : DPath H ι} (hw : J1Sequence w v) : Tendsto w atTop (𝓝 v) := by
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  intro s hs hv
  exact hs w v hw hv

instance {H : ℝ} {ι : Type*} : MeasurableSpace (DPath H ι) := borel _
instance {H : ℝ} {ι : Type*} : BorelSpace (DPath H ι) := ⟨rfl⟩

/-- Use the Borel sigma-algebra of uniform convergence for continuous paths. -/
instance clockContinuousMeasurableSpace {H : ℝ} {ι : Type*} :
    MeasurableSpace C(ClockInterval H, ι → ℝ) := borel _
instance clockContinuousBorelSpace {H : ℝ} {ι : Type*} :
    BorelSpace C(ClockInterval H, ι → ℝ) := ⟨rfl⟩

section PathLaws

variable {ι : Type*} [Fintype ι] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {Ω' : Type*} [MeasurableSpace Ω']

/-- Weak convergence of Borel laws of full-path versions, with a single
exceptional null set for the entire path in each row. -/
def J1Weak (H : ℝ) (μ : (n : ℕ) → Measure (Ω n)) (ν : Measure Ω')
    (X : (n : ℕ) → Ω n → ℝ → ι → ℝ) (Y : Ω' → ℝ → ι → ℝ) : Prop :=
  ∃ (W : (n : ℕ) → Ω n → DPath H ι) (V : Ω' → DPath H ι),
    (∀ n, ∀ᵐ ω ∂μ n, ∀ t : ClockInterval H, (W n ω).val t = X n ω t) ∧
    (∀ᵐ ω ∂ν, ∀ t : ClockInterval H, (V ω).val t = Y ω t) ∧
    ∃ (_ : ∀ n, IsProbabilityMeasure (μ n)) (_ : IsProbabilityMeasure ν),
      TendstoInDistribution W atTop V μ ν

/-- On a compact interval the compact-open topology on continuous maps
is uniform convergence. -/
def UniformWeak (H : ℝ) (μ : (n : ℕ) → Measure (Ω n)) (ν : Measure Ω')
    (X : (n : ℕ) → Ω n → ℝ → ι → ℝ) (Y : Ω' → ℝ → ι → ℝ) : Prop :=
  ∃ (W : (n : ℕ) → Ω n → C(ClockInterval H, ι → ℝ))
    (V : Ω' → C(ClockInterval H, ι → ℝ)),
    (∀ n, ∀ᵐ ω ∂μ n, ∀ t : ClockInterval H, W n ω t = X n ω t) ∧
    (∀ᵐ ω ∂ν, ∀ t : ClockInterval H, V ω t = Y ω t) ∧
    ∃ (_ : ∀ n, IsProbabilityMeasure (μ n)) (_ : IsProbabilityMeasure ν),
      TendstoInDistribution W atTop V μ ν

end PathLaws

/-- Affine interpolation of the raw observations. A partial final mesh
cell has right endpoint H and uses the observation at H. -/
def polygon {ι : Type*} (H : ℝ) (N : ℕ) (w : ℝ → ι → ℝ) (t : ℝ) : ι → ℝ :=
  if H = 0 ∨ t = H then w t else
    let k := ⌊(N : ℝ) * t⌋₊
    let a : ℝ := k / (N : ℝ)
    let b : ℝ := min H (((k : ℝ) + 1) / (N : ℝ))
    let θ := (t - a) / (b - a)
    fun i => (1 - θ) * w a i + θ * w b i

end NestedSampling

end

/-! ## Observed paths and the joint theorem -/

namespace NestedSampling

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology ENNReal

noncomputable section

variable {d m l : ℕ}

/-- Row n has N = n+2 labelled live particles. -/
def population (n : ℕ) : ℝ := n + 2

def completed (n : ℕ) (t : ℝ) : ℕ := ⌊population n * t⌋₊

def recordMean (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ) : ℝ :=
  liveMean M.toSamplerData n ω 0 f + (∑ i ∈ Finset.range k, f (birth M.toSamplerData n ω (i+1))) / population n

/-- A partial cell contributes the corresponding fraction of its newborn. -/
def recordAt (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f : Point d → ℝ) : ℝ :=
  let k := completed n t
  let θ := population n * t - k
  if θ = 0 then recordMean M n ω k f
  else recordMean M n ω k f + θ * f (birth M.toSamplerData n ω (k+1)) / population n

def currentMass (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => M.mass (live M.toSamplerData n ω k i))

def revealedMass (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  if k = 0 then 1 else M.mass (deleted M.toSamplerData n ω k)

/-- The two logarithmic clocks are defined on one full-measure event for all k. -/
def PositiveCutoffs (M : Model d) : Prop :=
  ∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k,
    0 < currentMass M n ω k ∧ 0 < revealedMass M n ω k

/-- Section 2. The moving cut acts on the initial particles and every recorded birth. -/
def observation (M : Model d) (F : Tests M m l) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    Coord m l → ℝ
  | .record i => recordAt M n ω t (F.record i)
  | .cut i => recordAt M n ω t (cutTest M (r t) (F.base i))
  | .current => currentMass M n ω (completed n t)
  | .revealed => revealedMass M n ω (completed n t)
  | .currentClock => -Real.log (currentMass M n ω (completed n t))
  | .revealedClock => -Real.log (revealedMass M n ω (completed n t))
  | .live i => liveMean M.toSamplerData n ω (completed n t) (F.base i)
  | .evidence => total M.toSamplerData n ω (completed n t)

def fluctuation (M : Model d) (F : Tests M m l) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (c : Coord m l) : ℝ :=
  Real.sqrt (population n) * (observation M F n ω t c - centre M F t c)

abbrev LimitPaths (H : ℝ) (ι : Type*) := C(ClockInterval H, ι → ℝ)

/-- Extend evaluation to a real argument for the mesh formulas. All law
statements below observe this function only on the closed clock interval. -/
def pathValue {H : ℝ} {ι : Type*} (w : LimitPaths H ι) (t : ℝ) : ι → ℝ :=
  if ht : t ∈ Icc 0 H then w ⟨t, ht⟩ else 0

def covEntry {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → ℝ → ι → ℝ) (s : ℝ) (i : ι) (t : ℝ) (j : ι) : ℝ :=
  (∫ ω, W ω s i * W ω t j ∂μ) - (∫ ω, W ω s i ∂μ) * (∫ ω, W ω t j ∂μ)

/-- Finite linear combinations at arbitrary coordinate-time pairs give the
entire joint Gaussian law, including singular cases and cross-covariances. -/
def GaussianPathLaw (M : Model d) (F : Tests M m l) (H : ℝ)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) : Prop :=
  (∀ s t : ClockInterval H, ∀ i j,
    covEntry ν.toMeasure pathValue s i t j = limitCov M F s i t j) ∧
  ∀ (k : ℕ) (t : Fin k → ClockInterval H) (c : Fin k → Coord m l) (a : Fin k → ℝ),
    let q := ∑ i, ∑ j, a i * a j * limitCov M F (t i) (c i) (t j) (c j)
    0 ≤ q ∧ ν.toMeasure.map (fun w => ∑ i, a i * w (t i) (c i)) =
      gaussianReal 0 q.toNNReal

def pathSup {ι : Type*} [Fintype ι] (H : ℝ) (w : ℝ → ι → ℝ) : ℝ :=
  ⨆ t : ClockInterval H, ‖w t‖

def coordinateProduct {ι : Type*} {H : ℝ} {k : ℕ}
    (t : Fin k → ClockInterval H) (c : Fin k → ι) (w : ℝ → ι → ℝ) : ℝ :=
  ∏ i, w (t i) (c i)

/-- Section 4, for each of the raw path and its polygon. -/
structure PathMoments (M : Model d) (F : Tests M m l) (H : ℝ)
    (W : (n : ℕ) → Noise M.toSamplerData n → ℝ → Coord m l → ℝ)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) : Prop where
  finiteRow : ∀ n j : ℕ, Integrable (fun ω => pathSup H (W n ω) ^ j) (runLaw M.toSamplerData n)
  finiteLimit : ∀ j : ℕ, Integrable (fun w => pathSup H (pathValue w) ^ j) ν.toMeasure
  evenBound : ∀ k : ℕ, 0 < k → ∃ B : ℝ, ∀ n,
    (∫ ω, pathSup H (W n ω) ^ (2*k) ∂runLaw M.toSamplerData n) ≤ B
  supMoments : ∀ j : ℕ, 0 < j → Tendsto
    (fun n => ∫ ω, pathSup H (W n ω) ^ j ∂runLaw M.toSamplerData n) atTop
    (𝓝 (∫ w, pathSup H (pathValue w) ^ j ∂ν.toMeasure))
  mixed : ∀ (k : ℕ) (t : Fin k → ClockInterval H) (c : Fin k → Coord m l),
    (∀ n, Integrable (fun ω => coordinateProduct t c (W n ω)) (runLaw M.toSamplerData n)) ∧
    Integrable (fun w => coordinateProduct t c (pathValue w)) ν.toMeasure ∧
    Tendsto (fun n => ∫ ω, coordinateProduct t c (W n ω) ∂runLaw M.toSamplerData n) atTop
      (𝓝 (∫ w, coordinateProduct t c (pathValue w) ∂ν.toMeasure))
  uniformMean : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H,
    ∀ c, |∫ ω, W n ω t c ∂runLaw M.toSamplerData n| < ε
  uniformCov : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H,
    ∀ i j, |covEntry (runLaw M.toSamplerData n) (W n) s i t j - limitCov M F s i t j| < ε

/-- The last two displays of the moments paragraph, on the original data scale. -/
structure ObservationMoments (M : Model d) (F : Tests M m l) (H : ℝ) : Prop where
  bias : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ c,
    Real.sqrt (population n) *
      |(∫ ω, observation M F n ω t c ∂runLaw M.toSamplerData n) - centre M F t c| < ε
  covariance : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
    |population n * covEntry (runLaw M.toSamplerData n) (observation M F n) s i t j -
      limitCov M F s i t j| < ε

/-- Supremum on the horizon followed by the scalar Lᵖ norm under the row law. -/
def supError {Ω : Type*} (H : ℝ) (f : Ω → ℝ → ℝ) (ω : Ω) : ℝ :=
  ⨆ t : ClockInterval H, |f ω t|

def errorNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H : ℝ)
    (p : ℕ) (f : Ω → ℝ → ℝ) : ℝ :=
  (∫ ω, supError H f ω ^ p ∂μ) ^ ((p : ℝ)⁻¹)

def VanishesInL2 (M : Model d) (H : ℝ) (e : (n : ℕ) → Noise M.toSamplerData n → ℝ → ℝ) : Prop :=
  (∀ n, Integrable (fun ω => supError H (e n) ω ^ 2) (runLaw M.toSamplerData n)) ∧
  Tendsto (fun n => errorNorm (runLaw M.toSamplerData n) H 2 (e n)) atTop (𝓝 0)

inductive CutoffKind | current | revealed

def massCoord (h : CutoffKind) : Coord m l :=
  match h with | .current => .current | .revealed => .revealed

def clockCoord (h : CutoffKind) : Coord m l :=
  match h with | .current => .currentClock | .revealed => .revealedClock

/-- Finite-population boundary correction for the i-th live test. -/
def correctedCut (M : Model d) (F : Tests M m l) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (i : Fin l) : ℝ :=
  let Y := fluctuation M F n ω t
  if t = 0 then Y (.cut i)
  else Y (.cut i) - tau M (r t) (F.base i) * Y (.cut F.oneIndex)

def clockError (M : Model d) (F : Tests M m l) (h : CutoffKind)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  let Y := fluctuation M F n ω t
  Y (clockCoord h) + Y (massCoord h) / r t

structure CompanionEstimates (M : Model d) (F : Tests M m l) (H : ℝ) : Prop where
  live : ∀ i, VanishesInL2 M H (fun n ω t =>
    fluctuation M F n ω t (.live i) - correctedCut M F n ω t i)
  mass : ∀ h, VanishesInL2 M H (fun n ω t =>
    let Y := fluctuation M F n ω t
    Y (massCoord h) + r t * Y (.cut F.oneIndex))
  clock : ∀ h, VanishesInL2 M H (fun n ω t =>
    let Y := fluctuation M F n ω t
    Y (clockCoord h) - Y (.cut F.oneIndex))
  taylor : ∀ h (k : ℕ), 0 < k →
    (∀ n, Integrable (fun ω => supError H (clockError M F h n) ω ^ (2*k)) (runLaw M.toSamplerData n)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      errorNorm (runLaw M.toSamplerData n) H (2*k) (clockError M F h n) ≤ C / Real.sqrt (population n)

inductive EvidencePart | dead | remainder | total
  deriving DecidableEq

instance : Fintype EvidencePart where
  elems := {.dead, .remainder, .total}
  complete c := by cases c <;> simp

/-- Append the three evidence coordinates to the original vector, preserving their joint law. -/
def withEvidence (M : Model d) (F : Tests M m l) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    Coord m l ⊕ EvidencePart → ℝ
  | .inl c => fluctuation M F n ω t c
  | .inr .dead => Real.sqrt (population n) * (deadSum M.toSamplerData n ω (completed n t) - deadCentre M t)
  | .inr .remainder => Real.sqrt (population n) *
      (liveRemainder M.toSamplerData n ω (completed n t) - remainderCentre M t)
  | .inr .total => fluctuation M F n ω t .evidence

def withEvidenceLimit (M : Model d) (F : Tests M m l) {H : ℝ}
    (w : LimitPaths H (Coord m l)) (t : ℝ) : Coord m l ⊕ EvidencePart → ℝ
  | .inl c => pathValue w t c
  | .inr .dead => pathValue w t .evidence - r t * pathValue w t (.live F.likelihoodIndex)
  | .inr .remainder => r t * pathValue w t (.live F.likelihoodIndex)
  | .inr .total => pathValue w t .evidence

/-- The real-valued output at positive tolerance uses the proved finite hit. -/
def stoppedTotal (M : Model d) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  by
    classical
    exact total M.toSamplerData n ω (Nat.find (stopExists_of_pos M n ω hδ))

theorem reportedEvidence_of_pos (M : Model d) {δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : reportedEvidence M.toSamplerData n ω δ = some (stoppedTotal M hδ n ω) := by
  classical
  simp [reportedEvidence, stopTime, stopExists_of_pos M n ω hδ, stoppedTotal]

/-- The unique deterministic crossing is independent of the observation horizon.
The stopped CLT uses a horizon strictly beyond that crossing. -/
def StoppedEvidenceCLT (M : Model d) (F : Tests M m l) (H : ℝ) : Prop :=
  ∀ (δ : ℝ) (hδ : 0 < δ), ∃ tδ : ℝ, 0 < tδ ∧ remainderCentre M tδ = δ * deadCentre M tδ ∧
    (∀ s : ℝ, 0 < s → remainderCentre M s = δ * deadCentre M s → s = tδ) ∧
    (∀ n, AEMeasurable (fun ω => stopIndex M.toSamplerData n ω δ) (runLaw M.toSamplerData n)) ∧
    (∀ n ω, stopExists M.toSamplerData n ω δ) ∧
    (tδ < H →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
        {ω | ε ≤ |(stopIndex M.toSamplerData n ω δ : ℝ) / population n - tδ|}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun n ω => Real.sqrt (population n) * (stoppedTotal M hδ n ω - M.evidence))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 (limitCov M F tδ .evidence tδ .evidence).toNNReal))

/-- The statement to be proved. The probability on continuous paths is a conclusion.
Each n uses the product law of the finite sampler with N = n+2. -/
theorem generalJointCLT (M : Model d) (F : Tests M m l) (H : ℝ) (hH : 0 ≤ H) :
    PositiveCutoffs M ∧ massRegular M ∧ backwardRegular M H ∧ covarianceRegular M F H ∧
    (∃ ν : ProbabilityMeasure (LimitPaths H (Coord m l)),
      GaussianPathLaw M F H ν ∧
      J1Weak H (runLaw M.toSamplerData) ν.toMeasure (fluctuation M F) pathValue ∧
      UniformWeak H (runLaw M.toSamplerData) ν.toMeasure
        (fun n ω => polygon H (n+2) (fluctuation M F n ω)) pathValue ∧
      PathMoments M F H (fluctuation M F) ν ∧
      PathMoments M F H (fun n ω => polygon H (n+2) (fluctuation M F n ω)) ν ∧
      J1Weak H (runLaw M.toSamplerData) ν.toMeasure (withEvidence M F) (withEvidenceLimit M F)) ∧
    ObservationMoments M F H ∧ CompanionEstimates M F H ∧ StoppedEvidenceCLT M F H := by
  sorry

end
end NestedSampling
