module

public import ParticleGrowingDrivingBirth
public import ParticleGrowingDrivingInitial
public import RefreshDrivingVector
public import GeneralDrivingVector
import all BackwardNoiseProjection

/-! # Joint limit of the initial cloud and the individual birth innovations

Finite-dimensional analogues of G2T.21, G2T.37–39 and G2T.49–50 under
the growing-batch row law. Each completed batch uses the test at its own
right endpoint on the logarithmic grid. Initial tests may be square
integrable and birth tests bounded Borel curves uniformly continuous
in time in the physical sup norm. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Matrix Set NestedSampling
namespace ParticleReview.Growing
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

variable (hrev : S.Reversible) (K : ∀ n, Width n)
  (hp : Tendsto (fun n => fraction (K n)) atTop (nhds 0))
include hrev hp

/-- Joint scalar projections with separately prescribed initialization and innovation tests. -/
theorem generalDrivingNoise_projection_clt (hH : 0 ≤ H) (t : Fin p → ClockInterval H)
    (g : Fin p → Point d → ℝ) (U : Fin p → ℝ → Point d → ℝ)
    (hg : ∀ i, Measurable (g i)) (hL : ∀ i, MemLp (g i) 2 M.prior)
    (hcurve : ∀ i, (∀ s ∈ Icc 0 H, Measurable (U i s)) ∧
      (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U i s x| ≤ B) ∧ UniformTimeTest H (U i))
    (c : Fin p → ℝ) :
    let q := ∑ i, ∑ j, c i * c j * generalDrivingCov M (t i) (g i) (U i) (t j) (g j) (U j)
    0 ≤ q ∧ TendstoInDistribution (fun n ω => ∑ i, c i * generalDrivingNoise S (t i) (g i) (U i) (K n) ω)
      atTop id (fun n => runLaw M (K n)) (gaussianReal 0 q.toNNReal) := by
  let G (x : Point d) := ∑ i, c i * g i x
  have hU i s (hs : s ∈ Icc 0 H) : Measurable (U i s) := (hcurve i).1 s hs
  have uU i : UniformTimeTest H (U i) := (hcurve i).2.2
  choose C hC using fun i => (hcurve i).2.1
  let B := ∑ i, |C i|
  have bU i s (hs : s ∈ Icc 0 H) x : |U i s x| ≤ B := (hC i s hs x).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  have hG : Measurable G := Finset.measurable_sum _ fun i _ => (hg i).const_mul _
  have hG₂ : MemLp G 2 M.prior := memLp_finsetSum _ fun i _ => (hL i).const_mul _
  let X n k i := batchInnovation S (K n) k (U i (time (K n) (k+1)))
  let W (n : ℕ) (ω : Noise M (K n)) (i : Fin p) := ∑ k ∈ Finset.range (completed (K n) (t i)), X n k i ω
  let Y (n : ℕ) (ω : Noise M (K n)) := ∑ i, c i * (W n ω i / Real.sqrt (population n))
  have hY n : AEMeasurable (Y n) (runLaw M (K n)) := Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
    ((measurable_drivingSum S (t i) (U i) (K n) (hU i)).aemeasurable).const_mul _
  have hstable (A : (n : ℕ) → Noise M (K n) → ℂ) (hA : ∀ n, Measurable[historyFiltration M (K n) 0] (A n))
      (bA : ∀ n ω, ‖A n ω‖ ≤ 1) (u : ℝ) :=
    finiteEventBirth_projection S hrev K hp hH t U hU bU uU c A hA bA u
  have hnonneg := (hstable (fun _ _ => 1) (fun _ => measurable_const)
    (fun _ _ => (norm_one (α := ℂ)).le) 0).1
  have h := initial_add_of_birth_factorization S K hG hG₂ Y hY
    hnonneg (fun A hA bA u => by
      have he (n : ℕ) (ω : Noise M (K n)) : u * Y n ω =
          u / Real.sqrt (population n) * ∑ i, c i * W n ω i := by
        simp only [Y, ← mul_div_assoc, ← Finset.sum_div, div_mul_eq_mul_div]
      simpa only [he, W, X] using (hstable A hA bA u).2)
  have hinit : (∫ x, G x ∂M.prior) = ∑ i, c i * ∫ x, g i x ∂M.prior := by
    dsimp only [G]
    rw [integral_finsetSum _ fun i _ => ((hL i).integrable (by norm_num)).const_mul _]
    simp only [integral_const_mul]
  have he n (ω : Noise M (K n)) : centeredRecord S (K n) ω 0 G + Y n ω =
        ∑ i, c i * generalDrivingNoise S (t i) (g i) (U i) (K n) ω := by
    have hsum : (∑ i, G (ω.1 i)) / population n =
        ∑ i, c i * ((∑ l, g i (ω.1 l)) / population n) := by
      unfold G
      rw [Finset.sum_comm, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, mul_div_assoc]
    rw [centeredRecord_zero, hinit, hsum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    unfold Y
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [generalDrivingNoise, centeredRecord_zero]
    dsimp only [W, X]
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
  simpa only [he, hv] using h

theorem generalDrivingCovMatrix_posSemidef (hH : 0 ≤ H) (t : Fin p → ClockInterval H)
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
    have h := (generalDrivingNoise_projection_clt S hrev K hp hH t g U hg hL hcurve c).1
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum, generalDrivingCovMatrix]
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    ring

/-- All coordinates use the same actual row. Zero initial tests or zero birth curves
allow either source to appear separately alongside backward-tested records. -/
theorem generalDrivingNoise_vector_clt (hH : 0 ≤ H) (t : Fin p → ClockInterval H)
    (g : Fin p → Point d → ℝ) (U : Fin p → ℝ → Point d → ℝ)
    (hg : ∀ i, Measurable (g i)) (hL : ∀ i, MemLp (g i) 2 M.prior)
    (hcurve : ∀ i, (∀ s ∈ Icc 0 H, Measurable (U i s)) ∧
      (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U i s x| ≤ B) ∧ UniformTimeTest H (U i)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      generalDrivingNoise S (t i) (g i) (U i) (K n) ω)) atTop id
      (fun n => runLaw M (K n)) (multivariateGaussian 0 (generalDrivingCovMatrix M t g U)) := by
  exact @gaussianVector_clt_of_projections (Fin p) _ _ (fun n => Noise M (K n))
    (fun n => inferInstanceAs (MeasurableSpace (Noise M (K n)))) (fun n => runLaw M (K n)) (fun _ => inferInstance)
    (fun n ω i => generalDrivingNoise S (t i) (g i) (U i) (K n) ω)
    (fun n i => (measurable_generalDrivingNoise S (t i) (g i) (U i) (K n) (hg i)
      (hcurve i).1).aemeasurable)
    _ (generalDrivingCovMatrix_posSemidef S hrev K hp hH t g U hg hL hcurve)
    (fun c => (generalDrivingNoise_projection_clt S hrev K hp hH t g U hg hL hcurve c).2)

/-- G2T.50 with the full ordered response in both slots. -/
theorem backwardNoise_vector_clt (hH : 0 ≤ H)
    (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => backwardNoise S (t i) (f i) (K n) ω))
      atTop id (fun n => runLaw M (K n)) (multivariateGaussian 0 (S.xiCovMatrix t f)) := by
  have hcurve i := S.backward_testCurve_on_horizon (t i) (f i) (hf i) (bf i)
  have h₀ : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, hH⟩
  exact generalDrivingNoise_vector_clt S hrev K hp hH t
    (fun i => refreshBackward M S.moves 0 (t i) (f i))
    (fun i s => refreshBackward M S.moves s (t i) (f i)) (fun i => (hcurve i).1 0 h₀)
    (fun i => by
      obtain ⟨B,hB⟩ := (hcurve i).2.1
      exact .of_bound ((hcurve i).1 0 h₀).aestronglyMeasurable B (ae_of_all _ (hB 0 h₀))) hcurve

end ParticleReview.Growing
