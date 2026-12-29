module

public import ParticleAdaptiveClockComparison
public import ParticleAdaptivePhysicalMoments
public import ParticleAdaptiveCutMoments

/-! # Joint lists of records, moving cuts, physical masses and log clocks

A physical entry uses the strict unit cut in the limiting record field.
The coefficient is evaluated at that entry's own terminal time. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {H : ℝ}

inductive PhysicalTest (d : ℕ)
  | recordCut (f : RecordCutTest d)
  | mass (h : CutoffKind)
  | logClock (h : CutoffKind)

namespace PhysicalTest

def basis : PhysicalTest d → RecordCutTest d
  | .recordCut f => f
  | .mass _ | .logClock _ => .unitCut d

def weight (f : PhysicalTest d) (t : ℝ) : ℝ :=
  match f with
  | .mass _ => -r t
  | .recordCut _ | .logClock _ => 1

theorem continuous_weight (f : PhysicalTest d) : Continuous f.weight := by
  cases f <;> unfold weight <;> simp [r] <;> fun_prop

theorem abs_weight_le (f : PhysicalTest d) {t : ℝ} (ht : 0 ≤ t) : |f.weight t| ≤ 1 := by
  cases f <;> simp [weight, r, abs_of_pos (exp_pos _), ht]

def centre (f : PhysicalTest d) (M : Model d) (t : ℝ) : ℝ :=
  match f with
  | .recordCut g => fluidRecordMean M t (g.test M t)
  | .mass _ => r t
  | .logClock _ => t

end PhysicalTest

/-- G5.57–59 with the two signed projection coefficients. -/
def physicalCov (M : Model d) (c C κ : ℝ) (s : ℝ) (f : PhysicalTest d)
    (t : ℝ) (g : PhysicalTest d) : ℝ :=
  f.weight s * g.weight t * oracleXiCov M c C κ s (f.basis.test M s) t (g.basis.test M t)

namespace AdaptiveRule
variable (S : AdaptiveRule M) (F : Fin a → PhysicalTest d)

def physicalObservation (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (i : Fin a) : ℝ :=
  match F i with
  | .recordCut f => S.recordAt n ω t (f.test M t)
  | .mass h => S.cutoffAt h n ω t
  | .logClock h => -log (S.cutoffAt h n ω t)

def physicalValue (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (i : Fin a) : ℝ :=
  sqrt (population n) * (S.physicalObservation F n ω t i - (F i).centre M t)

theorem measurable_physicalValue (n : ℕ) (t : ℝ) (i : Fin a) :
    Measurable (fun ω => S.physicalValue F n ω t i) := by
  unfold physicalValue physicalObservation
  cases F i with
  | recordCut f => exact S.measurable_recordCutValue (fun _ : Fin 1 => f) n t 0
  | mass h => exact S.measurable_scaledMass h n t
  | logClock h => exact S.measurable_scaledLogClock h n t

def physicalPolygon (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :=
  polygon H (n+2) (S.physicalValue F n ω)

def physicalPolygonPath (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : LimitPaths H (Fin a) :=
  polygonPath (by omega : 0 < n+2) H (S.physicalValue F n ω)

theorem measurable_physicalPolygonPath (H : ℝ) (n : ℕ) :
    Measurable (S.physicalPolygonPath F H n) :=
  measurable_polygonPath (by omega : 0 < n+2) (S.physicalValue F n)
    (fun t _ => S.measurable_physicalValue F n t)

end AdaptiveRule
end ParticleReview
