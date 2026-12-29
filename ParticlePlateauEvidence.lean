module

public import ParticlePlateauRank
public import ParticlePlateauPayoffClock
public import ParticleTargetCovariance

/-! # Completed evidence for a finite prior with score ties

All entries use the same row. The comparison likelihood is used only in
the dynamics. The observed score, or any signed state payoff, is integrated
with the exact deletion widths and the final post-replacement live mean. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Plateau.Weights
variable {m d a : ℕ} {M : Model d} {S : RefreshSchedule M}
  (w : Weights m) (P : RankPresentation S (Fin m × U))
  {H : ℝ} (T : Fin M.T → w.Transition)

def payoffReport (hH : 0 ≤ H) (g : Fin m → ℝ) : TargetReport (Fin m × U) H :=
  ⟨.total, ⟨H,hH,le_rfl⟩, fun x => g x.1, measurable_payoff g, bounded_payoff g,
    fun _ h => nomatch h⟩

def estimate (H : ℝ) (g : Fin m → ℝ) (n : ℕ) :=
  P.targetTotalAt H (fun x => g x.1) n

def error (H : ℝ) (g : Fin m → ℝ) (n : ℕ)
    (ζ : RankPresentation.TargetNoise M (Fin m × U) n) : ℝ :=
  Real.sqrt (population n) * (estimate P H g n ζ - ∑ i, w.p i * g i)

/-- A single covariance matrix for all the real-valued state marks.
Both the prior contribution and the subsequent innovations are included. -/
def evidenceCov (hH : 0 ≤ H) (g : Fin a → Fin m → ℝ) : Matrix (Fin a) (Fin a) ℝ :=
  targetReportCov P (fun i => (T i).kernel) (fun j => payoffReport hH (g j))

/-- Joint law including mixed moments, scaled bias and actual covariance. -/
def EvidenceLaw (H : ℝ) (g : Fin a → Fin m → ℝ) (C : Matrix (Fin a) (Fin a) ℝ) : Prop :=
  let G := multivariateGaussian 0 C
  C.PosSemidef ∧
  TendstoInDistribution (fun n ζ => WithLp.toLp 2 (fun i => w.error P H (g i) n ζ))
    atTop id P.targetLaw G ∧
  (∀ k : ℕ, ∀ j : Fin k → Fin a,
    (∀ n, Integrable (fun ζ => ∏ l, w.error P H (g (j l)) n ζ) (P.targetLaw n)) ∧
    Integrable (fun z => ∏ l, z (j l)) G ∧
    Tendsto (fun n => ∫ ζ, ∏ l, w.error P H (g (j l)) n ζ ∂P.targetLaw n)
      atTop (𝓝 (∫ z, ∏ l, z (j l) ∂G))) ∧
  (∀ i n, MemLp (estimate P H (g i) n) 2 (P.targetLaw n)) ∧
  (∀ i, Tendsto (fun n => Real.sqrt (population n) *
    ((∫ ζ, estimate P H (g i) n ζ ∂P.targetLaw n) - ∑ j, w.p j * g i j)) atTop (𝓝 0)) ∧
  (∀ i j, Tendsto (fun n => population n * covariance (estimate P H (g i) n)
    (estimate P H (g j) n) (P.targetLaw n)) atTop (𝓝 (C i j)))

theorem payoff_centre_eq (hp : P.prior = w.prior) (hH : 0 ≤ H) (g : Fin m → ℝ) :
    targetCentre P (payoffReport hH g) = ∑ i, w.p i * g i := by
  change (∫ x, g x.1 ∂P.prior) = _
  rw [hp, w.integral_payoff]

/-- The completed-total theorem applies even before a nonzero jump has
cleared, and at horizon zero. There is no mixing assumption. -/
theorem evidenceCLT (hrev : S.Reversible)
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (hH : 0 ≤ H) (g : Fin a → Fin m → ℝ) :
    w.EvidenceLaw P H g (w.evidenceCov P T hH g) := by
  have hs (i) : (payoffReport hH (g i)).Supported P := fun e => nomatch e
  have hl := nativeJointCLT P hrev h hH (fun i => payoffReport hH (g i)) hs
  simp only [targetValue, w.payoff_centre_eq P h.1] at hl
  exact hl

theorem estimate_constant (H c : ℝ) (n : ℕ)
    (ζ : RankPresentation.TargetNoise M (Fin m × U) n) :
    estimate P H (fun _ => c) n ζ = c :=
  P.targetTotalAt_const H c n ζ

theorem error_constant (H c : ℝ) (n : ℕ)
    (ζ : RankPresentation.TargetNoise M (Fin m × U) n) :
    w.error P H (fun _ => c) n ζ = 0 := by
  rw [error, estimate_constant, ← Finset.sum_mul, w.total, one_mul, sub_self, mul_zero]

end ParticleReview.Plateau.Weights
