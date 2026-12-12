module

public import BackwardNoiseVector
public import StoppingMeasurability

/-! # Finite joint projections of the initialization and birth noise (G2T.37–39, G4.68) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Matrix Set
namespace NestedSampling
variable {d p : ℕ} {H : ℝ}

/-- Covariance matrix allowing distinct initial and birth tests at each coordinate. -/
def generalDrivingCovMatrix (M : Model d) (t : Fin p → ClockInterval H)
    (g : Fin p → Point d → ℝ) (U : Fin p → ℝ → Point d → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => generalDrivingCov M (t i) (g i) (U i) (t j) (g j) (U j)

theorem measurable_generalDrivingNoise (M : Model d) (t : ClockInterval H)
    (g : Point d → ℝ) (U : ℝ → Point d → ℝ) (n : ℕ) (hg : Measurable g)
    (_bg : ∃ B : ℝ, ∀ x, |g x| ≤ B)
    (hm : ∀ s ∈ Icc 0 H, Measurable (U s))
    (bm : ∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U s x| ≤ B) :
    Measurable (generalDrivingNoise M t g U n) := by
  let D := M.toSamplerData
  obtain ⟨B,hB⟩ := bm
  refine (measurable_const.mul ((measurable_liveMean D n 0 hg).sub measurable_const)).add ?_
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro k hk
  have hN : 0 < population n := by unfold population; positivity
  have hgrid : ((k+1 : ℕ) : ℝ) / population n ∈ Icc 0 H := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, ((div_le_iff₀ hN).mpr ?_).trans t.2.2⟩
    rw [mul_comm]
    exact (show ((k+1 : ℕ) : ℝ) ≤ completed n t by exact_mod_cast Finset.mem_range.mp hk).trans
      (Nat.floor_le (mul_nonneg hN.le t.2.1))
  exact (measurable_birthInnovation_completed D n k _ (hm _ hgrid) ⟨_,hB _ hgrid⟩).mono
    ((completedFiltration D n).le _) le_rfl

theorem generalDrivingCov_comm (M : Model d) (t : ℝ) (g : Point d → ℝ) (U : ℝ → Point d → ℝ)
    (v : ℝ) (h : Point d → ℝ) (V : ℝ → Point d → ℝ) :
    generalDrivingCov M t g U v h V = generalDrivingCov M v h V t g U := by
  have hcomm (E : (Point d → ℝ) → ℝ) (u w : Point d → ℝ) : testCov E u w = testCov E w u := by
    simp only [testCov, mul_comm]
  unfold generalDrivingCov
  rw [min_comm t v, hcomm _ g h]
  congr 1
  exact integral_congr_ae <| ae_of_all _ fun s => hcomm _ _ _

theorem generalDrivingCovMatrix_posSemidef (M : Model d) (hH : 0 ≤ H) (t : Fin p → ClockInterval H)
    (g : Fin p → Point d → ℝ) (U : Fin p → ℝ → Point d → ℝ)
    (hg : ∀ i, Measurable (g i)) (bg : ∀ i, ∃ B : ℝ, ∀ x, |g i x| ≤ B)
    (hcurve : ∀ i, (∀ s ∈ Icc 0 H, Measurable (U i s)) ∧
      (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U i s x| ≤ B) ∧ UniformTimeTest H (U i)) :
    (generalDrivingCovMatrix M t g U).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    exact generalDrivingCov_comm M (t j) (g j) (U j) (t i) (g i) (U i)
  · intro c
    have h := (generalDrivingNoise_projection_clt M hH t g U hg bg hcurve c).1
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum, generalDrivingCovMatrix]
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    ring

/-- All coordinates use the same actual row. Zero initial tests or zero birth curves
allow either source to appear separately alongside backward-tested records. -/
theorem generalDrivingNoise_vector_clt (M : Model d) (hH : 0 ≤ H) (t : Fin p → ClockInterval H)
    (g : Fin p → Point d → ℝ) (U : Fin p → ℝ → Point d → ℝ)
    (hg : ∀ i, Measurable (g i)) (bg : ∀ i, ∃ B : ℝ, ∀ x, |g i x| ≤ B)
    (hcurve : ∀ i, (∀ s ∈ Icc 0 H, Measurable (U i s)) ∧
      (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U i s x| ≤ B) ∧ UniformTimeTest H (U i)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      generalDrivingNoise M (t i) (g i) (U i) n ω)) atTop id
      (runLaw M.toSamplerData) (multivariateGaussian 0 (generalDrivingCovMatrix M t g U)) := by
  exact gaussianVector_clt_of_projections (runLaw M.toSamplerData)
    (fun n ω i => generalDrivingNoise M (t i) (g i) (U i) n ω)
    (fun n i => (measurable_generalDrivingNoise M (t i) (g i) (U i) n (hg i) (bg i)
      (hcurve i).1 (hcurve i).2.1).aemeasurable)
    _ (generalDrivingCovMatrix_posSemidef M hH t g U hg bg hcurve)
    (fun c => (generalDrivingNoise_projection_clt M hH t g U hg bg hcurve c).2)

end NestedSampling
