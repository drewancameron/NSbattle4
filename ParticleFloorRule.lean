module

public import ParticleAdaptiveRawObservations
public import ParticleAdaptiveRawCoupling
public import ParticleFloorKernel
public import ParticleFloorSurvivors

/-! # A temporary lower spectral bound on the survivor fit

Only the auxiliary rule tests the floor. Use the same fresh victim and
all N−1 survivors at every birth, including the last fractional cell.
Outside the exceptional event the raw fit is positive definite, so its
identity fallback is never used. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d) (κ m : ℝ)

open Classical in
def floorFit (n : ℕ) (X : Fin (n+1) → Point d) : Matrix (Fin d) (Fin d) ℝ :=
  if m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ κ • empiricalCov X
    then κ • empiricalCov X else m • 1

theorem measurable_floorFit (n : ℕ) : Measurable (floorFit (d := d) κ m n) := by
  have hc : Continuous (fun X : Fin (n+1) → Point d => κ • empiricalCov X) :=
    (continuous_const (y := κ)).smul continuous_empiricalCov
  exact Measurable.ite (isClosed_le continuous_const hc).measurableSet hc.measurable measurable_const

def floorRule : AdaptiveRule M :=
  gaussianRule M (fun n _ => floorFit κ m n) (fun n _ => measurable_floorFit κ m n)

theorem floorRule_floor : InGaussianFloor M (floorRule M κ m) m := by
  intro n k X o
  refine ⟨floorFit κ m n (X ∘ (victim M.toSamplerData X o).succAbove),?_,rfl⟩
  unfold floorFit
  split <;> first | assumption | exact le_rfl

variable {κ m} {n : ℕ}

def floorFailure (S : AdaptiveRule M) (κ m : ℝ) (n K : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | ∃ k ≤ K,
    let X := S.live n ω k
    let i := victim M.toSamplerData X (ω.2 k).1
    ¬ m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ κ • empiricalCov (X ∘ i.succAbove)}

theorem floorRule_agreement (hm : 0 < m) (H : ℝ) (ω : Noise M.toSamplerData n)
    (h : ω ∉ floorFailure M (floorRule M κ m) κ m n (completed n H)) :
    (rawRule M κ).PrefixAgreement (floorRule M κ m) ω (completed n H) := by
  let S := floorRule M κ m
  have hs (k : ℕ) (hk : k ≤ completed n H) :
      (rawRule M κ).select n k (S.live n ω k) (ω.2 k).1 =
      S.select n k (S.live n ω k) (ω.2 k).1 := by
    let X := S.live n ω k
    let i := victim M.toSamplerData X (ω.2 k).1
    have hl : m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ κ • empiricalCov (X ∘ i.succAbove) :=
      Classical.byContradiction fun hh => h ⟨k,hk,hh⟩
    change gaussianSchedule M (rawFit κ n (X ∘ i.succAbove)) =
      gaussianSchedule M (floorFit κ m n (X ∘ i.succAbove))
    rw [rawFit_eq_of_posDef (posDef_of_scalar_lower hm hl),floorFit,ite_eq_left hl]
  obtain ⟨hl,hb⟩ := (rawRule M κ).agreement_of_select S ω hs
  exact ⟨hl,hb⟩

/-- The same floor works for all powers. The second event refers to the
terminal mass of the auxiliary rule on its own cloud. -/
theorem floorRule_failure {q : ℝ} (hq : 0 < q) (hκ : 0 < κ) :
    ∃ m : ℝ, 0 < m ∧ ∀ D : ℕ, ∃ C : ℝ, ∀ (n K : ℕ),
      let S := floorRule M κ m
      let μ := runLaw M.toSamplerData n
      μ.real (floorFailure M S κ m n K) ≤
        C / population n ^ D + μ.real {ω | S.currentMass n ω K < q} := by
  obtain ⟨m,hm,h⟩ := survivor_floor_tail M hq hκ
  refine ⟨m,hm,fun D => ?_⟩
  obtain ⟨C,hC⟩ := h D
  refine ⟨C,?_⟩
  intro n K S μ
  apply le_trans _ (add_le_add (hC S n K) le_rfl)
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  rcases le_or_gt q (S.currentMass n ω K) with hl|hl
  · exact .inl ⟨hl,hω⟩
  · exact .inr hl

end ParticleReview
