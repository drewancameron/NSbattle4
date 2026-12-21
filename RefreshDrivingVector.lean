module

public import RefreshFiniteBirth
public import RefreshBackwardTime
public import GeneralDrivingVector
import all BackwardNoiseProjection

/-! # Joint limit of the initial cloud and the scheduled birth innovations

G2T.37–39 and G2T.49–50 on the physical row law. The initial tests need
only be square integrable. A birth test can be any bounded Borel curve
uniformly continuous in time in the physical sup norm. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Matrix Set
namespace NestedSampling.RefreshSchedule
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- G2T.37–39 on a physical row. The initial and birth tests are independent choices.
Birth event k+1 is evaluated at its right endpoint and included only when completed. -/
def generalDrivingNoise (t : ℝ) (g : Point d → ℝ) (U : ℝ → Point d → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * (NestedSampling.liveMean M.toSamplerData n ω 0 g - ∫ x, g x ∂M.prior) +
    (∑ k ∈ Finset.range (completed n t), S.birthInnovation n k
      (U (((k+1 : ℕ) : ℝ) / population n)) ω) / Real.sqrt (population n)

private theorem measurable_sum (t : ClockInterval H) (U : ℝ → Point d → ℝ) (n : ℕ)
    (hm : ∀ s ∈ Icc 0 H, Measurable (U s))
    (bm : ∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U s x| ≤ B) :
    Measurable (fun ω => (∑ k ∈ Finset.range (completed n t), S.birthInnovation n k
      (U (((k+1 : ℕ) : ℝ) / population n)) ω) / Real.sqrt (population n)) := by
  let D := M.toSamplerData
  obtain ⟨B,hB⟩ := bm
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro k hk
  have hN : 0 < population n := by unfold population; positivity
  have hgrid : ((k+1 : ℕ) : ℝ) / population n ∈ Icc 0 H := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, ((div_le_iff₀ hN).mpr ?_).trans t.2.2⟩
    rw [mul_comm]
    exact (show ((k+1 : ℕ) : ℝ) ≤ completed n t by exact_mod_cast Finset.mem_range.mp hk).trans
      (Nat.floor_le (mul_nonneg hN.le t.2.1))
  exact (S.measurable_birthInnovation_completed n k _ (hm _ hgrid) ⟨_,hB _ hgrid⟩).mono
    ((completedFiltration D n).le _) le_rfl

theorem measurable_generalDrivingNoise (t : ClockInterval H)
    (g : Point d → ℝ) (U : ℝ → Point d → ℝ) (n : ℕ) (hg : Measurable g)
    (hm : ∀ s ∈ Icc 0 H, Measurable (U s))
    (bm : ∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U s x| ≤ B) :
    Measurable (S.generalDrivingNoise t g U n) :=
  (measurable_const.mul ((NestedSampling.measurable_liveMean M.toSamplerData n 0 hg).sub
    measurable_const)).add (S.measurable_sum t U n hm bm)

/-- The backward-tested driving fluctuation at terminal time t (G2T.49). -/
def backwardNoise (t : ℝ) (f : Point d → ℝ) :=
  S.generalDrivingNoise t (refreshBackward M S.moves 0 t f) (fun s => refreshBackward M S.moves s t f)

def xiCovMatrix (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j => refreshXiCov M S.moves (t i) (f i) (t j) (f j)

variable {C : ℝ} (hdft : S.DriftBound H C)
include hdft

/-- Joint scalar projections with separately prescribed initialization and innovation tests. -/
theorem generalDrivingNoise_projection_clt (hH : 0 ≤ H) (t : Fin p → ClockInterval H)
    (g : Fin p → Point d → ℝ) (U : Fin p → ℝ → Point d → ℝ)
    (hg : ∀ i, Measurable (g i)) (hL : ∀ i, MemLp (g i) 2 M.prior)
    (hcurve : ∀ i, (∀ s ∈ Icc 0 H, Measurable (U i s)) ∧
      (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U i s x| ≤ B) ∧ UniformTimeTest H (U i))
    (c : Fin p → ℝ) :
    let q := ∑ i, ∑ j, c i * c j * generalDrivingCov M (t i) (g i) (U i) (t j) (g j) (U j)
    0 ≤ q ∧ TendstoInDistribution (fun n ω => ∑ i, c i * S.generalDrivingNoise (t i) (g i) (U i) n ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 q.toNNReal) := by
  let G (x : Point d) := ∑ i, c i * g i x
  have hU i s (hs : s ∈ Icc 0 H) : Measurable (U i s) := (hcurve i).1 s hs
  have uU i : UniformTimeTest H (U i) := (hcurve i).2.2
  choose C hC using fun i => (hcurve i).2.1
  let B := ∑ i, |C i|
  have bU i s (hs : s ∈ Icc 0 H) x : |U i s x| ≤ B := (hC i s hs x).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  have hG : Measurable G := Finset.measurable_sum _ fun i _ => (hg i).const_mul _
  have hG₂ : MemLp G 2 M.prior := memLp_finsetSum _ fun i _ => (hL i).const_mul _
  let D := M.toSamplerData
  let X n k i := S.birthInnovation n k (U i (((k+1 : ℕ) : ℝ) / population n))
  let W (n : ℕ) (ω : Noise D n) (i : Fin p) := ∑ k ∈ Finset.range (completed n (t i)), X n k i ω
  let Y (n : ℕ) (ω : Noise D n) := ∑ i, c i * (W n ω i / Real.sqrt (population n))
  have hY n : AEMeasurable (Y n) (runLaw D n) := Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
    ((S.measurable_sum (t i) (U i) n (hU i) ⟨B,bU i⟩).aemeasurable).const_mul _
  have hstable (A : (n : ℕ) → Noise D n → ℂ) (hA : ∀ n, Measurable[completedFiltration D n 0] (A n))
      (bA : ∀ n ω, ‖A n ω‖ ≤ 1) (u : ℝ) :=
    S.finiteEventBirth_projection hdft hH t U hU bU uU c A hA bA u
  have hnonneg := (hstable (fun _ _ => 1) (fun _ => measurable_const)
    (fun _ _ => (norm_one (α := ℂ)).le) 0).1
  have h := initial_add_of_birth_factorization D hG hG₂ Y hY
    hnonneg (fun A hA bA u => by
      have he (n : ℕ) (ω : Noise D n) : u * Y n ω =
          u / Real.sqrt (population n) * ∑ i, c i * W n ω i := by
        simp only [Y, ← mul_div_assoc, ← Finset.sum_div, div_mul_eq_mul_div]
      simpa only [he, W, X, D] using (hstable A hA bA u).2)
  have hinit : (∫ x, G x ∂M.prior) = ∑ i, c i * ∫ x, g i x ∂M.prior := by
    dsimp only [G]
    rw [integral_finsetSum _ fun i _ => ((hL i).integrable (by norm_num)).const_mul _]
    simp only [integral_const_mul]
  have he n (ω : Noise D n) : Real.sqrt (population n) *
      (NestedSampling.liveMean D n ω 0 G - ∫ x, G x ∂M.prior) + Y n ω =
        ∑ i, c i * S.generalDrivingNoise (t i) (g i) (U i) n ω := by
    rw [hinit, show NestedSampling.liveMean D n ω 0 G = _ from liveMean_combination D g c n ω,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    unfold Y
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [generalDrivingNoise, W, X, D]
    ring
  have hv : variance G M.prior + finiteBirthVariance M t U c =
      ∑ i, ∑ j, c i * c j * generalDrivingCov M (t i) (g i) (U i) (t j) (g j) (U j) := by
    rw [show variance G M.prior = _ from priorVariance_combination M g hL c, finiteBirthVariance,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_add, intervalIntegral.integral_of_le (le_min (t i).2.1 (t j).2.1),
      integral_Ioc_eq_integral_Ioo]
    rfl
  refine ⟨hv ▸ add_nonneg (variance_nonneg G M.prior)
    hnonneg, ?_⟩
  simpa only [he, hv, D] using h

theorem generalDrivingCovMatrix_posSemidef_of_drift (hH : 0 ≤ H) (t : Fin p → ClockInterval H)
    (g : Fin p → Point d → ℝ) (U : Fin p → ℝ → Point d → ℝ)
    (hg : ∀ i, Measurable (g i)) (hL : ∀ i, MemLp (g i) 2 M.prior)
    (hcurve : ∀ i, (∀ s ∈ Icc 0 H, Measurable (U i s)) ∧
      (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U i s x| ≤ B) ∧ UniformTimeTest H (U i)) :
    (generalDrivingCovMatrix M t g U).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    exact generalDrivingCov_comm M (t j) (g j) (U j) (t i) (g i) (U i)
  · intro c
    have h := (S.generalDrivingNoise_projection_clt hdft hH t g U hg hL hcurve c).1
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum, generalDrivingCovMatrix]
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    ring

/-- All coordinates use the same actual row. Zero initial tests or zero birth curves
allow either source to appear separately alongside backward-tested records. -/
theorem generalDrivingNoise_vector_clt_of_drift (hH : 0 ≤ H) (t : Fin p → ClockInterval H)
    (g : Fin p → Point d → ℝ) (U : Fin p → ℝ → Point d → ℝ)
    (hg : ∀ i, Measurable (g i)) (hL : ∀ i, MemLp (g i) 2 M.prior)
    (hcurve : ∀ i, (∀ s ∈ Icc 0 H, Measurable (U i s)) ∧
      (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U i s x| ≤ B) ∧ UniformTimeTest H (U i)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      S.generalDrivingNoise (t i) (g i) (U i) n ω)) atTop id
      (runLaw M.toSamplerData) (multivariateGaussian 0 (generalDrivingCovMatrix M t g U)) := by
  exact gaussianVector_clt_of_projections (runLaw M.toSamplerData)
    (fun n ω i => S.generalDrivingNoise (t i) (g i) (U i) n ω)
    (fun n i => (S.measurable_generalDrivingNoise (t i) (g i) (U i) n (hg i)
      (hcurve i).1 (hcurve i).2.1).aemeasurable)
    _ (S.generalDrivingCovMatrix_posSemidef_of_drift hdft hH t g U hg hL hcurve)
    (fun c => (S.generalDrivingNoise_projection_clt hdft hH t g U hg hL hcurve c).2)

/-- G2T.50 with the full ordered response in both slots. -/
theorem backwardNoise_vector_clt_of_drift (hH : 0 ≤ H)
    (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => S.backwardNoise (t i) (f i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (S.xiCovMatrix t f)) := by
  have hcurve i := S.backward_testCurve_on_horizon (t i) (f i) (hf i) (bf i)
  have h₀ : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, hH⟩
  exact S.generalDrivingNoise_vector_clt_of_drift hdft hH t
    (fun i => refreshBackward M S.moves 0 (t i) (f i))
    (fun i s => refreshBackward M S.moves s (t i) (f i)) (fun i => (hcurve i).1 0 h₀)
    (fun i => by
      obtain ⟨B,hB⟩ := (hcurve i).2.1
      exact .of_bound ((hcurve i).1 0 h₀).aestronglyMeasurable B (ae_of_all _ (hB 0 h₀))) hcurve

end NestedSampling.RefreshSchedule
