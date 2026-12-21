module

public import ParticleFamilyEstimate
public import ParticleFamilyTransfer
public import ParticleCovariance

/-! # G2. Observed coefficients and the covariance matrix at the capped hits

The matrix is intended for lists of threshold reports. Its four rows estimate
the signed coefficients for elapsed time, product survival, conditional mean
and unnormalised marked mass, respectively. Every coefficient and every
family sum is evaluated on the same row, including the cap fallback.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- The two fitted coefficients multiply the unit and marked cuts, in order.
The fit is defined as zero for non-threshold entries outside its domain. -/
def fittedCoefficients (q : Report d H) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ × ℝ :=
  match q.kind with
  | .threshold i =>
    let p := hitValue S H q.time q.mark 1 n ω
    let m := hitValue S H q.time q.mark 2 n ω
    if i = 0 then (-1,0)
    else if i = 1 then (p,0)
    else if i = 2 then (-m,1)
    else (0,p)
  | _ => (0,0)

/-- Apply the two fitted coefficients of each report to the corrected
family covariances, always using the two observed hit times. -/
def fittedThresholdCov (Q : Fin p → Report d H) (n : ℕ) (ω : Noise M.toSamplerData n) :
    Matrix (Fin p) (Fin p) ℝ := fun i j =>
  let q := Q i
  let z := Q j
  let a := fittedCoefficients S q n ω
  let b := fittedCoefficients S z n ω
  let U := fun _ : Point d => (1:ℝ)
  let K := fun f g => familyCovarianceFit S n ω (hitTime S H q.time n ω) f
    (hitTime S H z.time n ω) g
  a.1 * b.1 * K U U +
    a.1 * b.2 * K U z.mark +
    a.2 * b.1 * K q.mark U +
    a.2 * b.2 * K q.mark z.mark

theorem measurable_fittedCoefficients (q : Report d H) (n : ℕ) :
    Measurable (fittedCoefficients S q n) := by
  change Measurable (fun ω => fittedCoefficients S q n ω)
  have hp := measurable_hitValue S H q.time q.measurable 1 n
  have hm := measurable_hitValue S H q.time q.measurable 2 n
  unfold fittedCoefficients
  cases q.kind with
  | record | total => exact measurable_const
  | threshold i =>
    fin_cases i
    · exact measurable_const
    · exact hp.prodMk measurable_const
    · exact hm.neg.prodMk measurable_const
    · exact measurable_const.prodMk hp

/-- Both fitted coefficients stay uniformly bounded, so multiplying the two
consistent rows into a random family covariance preserves row L² convergence. -/
def BoundedCoefficient (M : Model d) (X : ∀ n, Noise M.toSamplerData n → ℝ) (a : ℝ) : Prop :=
  (∃ B : ℝ, ∀ n ω, |X n ω| ≤ B) ∧ RowL2 M (fun n ω => X n ω - a)

namespace BoundedCoefficient
variable {X Y Z : ∀ n, Noise M.toSamplerData n → ℝ} {a b c : ℝ}

theorem const (M : Model d) (a : ℝ) : BoundedCoefficient M (fun _ _ => a) a := by
  refine ⟨⟨|a|,fun _ _ => le_rfl⟩,fun _ => memLp_const _,?_⟩
  simp

theorem neg (hx : BoundedCoefficient M X a) :
    BoundedCoefficient M (fun n ω => -X n ω) (-a) := by
  obtain ⟨⟨B,hB⟩,hl⟩ := hx
  exact ⟨⟨B,fun n ω => by simpa using hB n ω⟩, (hl.const_mul (-1)).congr fun n ω => by ring⟩

theorem mul (hx : BoundedCoefficient M X a) (hy : BoundedCoefficient M Y b) :
    BoundedCoefficient M (fun n ω => X n ω * Y n ω) (a*b) := by
  obtain ⟨⟨A,hA⟩,hl⟩ := hx
  obtain ⟨⟨B,hB⟩,hm⟩ := hy
  exact ⟨⟨A*B,fun n ω => (abs_mul ..).trans_le (mul_le_mul (hA n ω) (hB n ω)
    (abs_nonneg _) ((abs_nonneg _).trans (hA n ω)))⟩,hl.mul_approx hm hA⟩

theorem scale (hx : BoundedCoefficient M X a) (hy : BoundedCoefficient M Y b)
    (hz : RowL2 M (fun n ω => Z n ω - c)) :
    RowL2 M (fun n ω => X n ω * Y n ω * Z n ω - a*b*c) :=
  (hx.mul hy).2.mul_approx hz (hx.mul hy).1.choose_spec

end BoundedCoefficient

theorem fittedCoefficients_limit (hrev : S.Reversible) (q : Report d H)
    (hq : ∃ i, q.kind = .threshold i) :
    BoundedCoefficient M (fun n ω => (fittedCoefficients S q n ω).1) (q.coefficients M).1 ∧
    BoundedCoefficient M (fun n ω => (fittedCoefficients S q n ω).2) (q.coefficients M).2 := by
  have h (i : Fin 4) : BoundedCoefficient M (hitValue S H q.time q.mark i) (hitCentre M q.time q.mark i) :=
    ⟨hitValue_bound S H q.time q.measurable q.bounded i,
      hitValue_limit S hrev q.time.2 q.measurable q.bounded i⟩
  obtain ⟨i,hi⟩ := hq
  simp only [fittedCoefficients,Report.coefficients,hi]
  fin_cases i
  · exact ⟨.const _ _, .const _ _⟩
  · exact ⟨h 1, .const _ _⟩
  · exact ⟨(h 2).neg, .const _ _⟩
  · exact ⟨.const _ _, h 1⟩

end ParticleReview
