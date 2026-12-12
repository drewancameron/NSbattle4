module

public import BackwardNoiseCLT
public import BirthFiniteCLT

/-! # Several terminal times for the backward driving field -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace NestedSampling
variable {d p : ℕ}

/-- The ordered backward response is constant in the starting time after its
terminal time. Consequently the same test curve has a uniform modulus on a
common horizon when individual birth sums have different terminal times. -/
theorem backward_testCurve_on_horizon (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ C : ℝ, ∀ x, |g x| ≤ C) → tau M a g = M.massAngularTrace m a g)
    {H : ℝ} (t : ClockInterval H) (f : Point d → ℝ) (hf : Measurable f)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (∀ s ∈ Icc 0 H, Measurable (backward M s t f)) ∧
    (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |backward M s t f x| ≤ B) ∧
    UniformTimeTest H (fun s => backward M s t f) := by
  obtain ⟨hF, ⟨B,hB⟩,hu⟩ := backward_testCurve M hm hτ t.2.1 le_rfl f hf bf
  have he (s : ℝ) : backward M s t f = backward M (min s t) t f := by
    rcases le_total s (t : ℝ) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, backward_eq_of_le M h, backward_eq_of_le M le_rfl]
  have hmin (s : ℝ) (hs : s ∈ Icc 0 H) : min s (t:ℝ) ∈ Icc 0 (t:ℝ) :=
    ⟨le_min hs.1 t.2.1, min_le_right ..⟩
  refine ⟨fun s hs => he s ▸ hF _ (hmin s hs),
    ⟨B, fun s hs => he s ▸ hB _ (hmin s hs)⟩, ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,huδ⟩ := hu ε hε
  refine ⟨δ,hδ,fun s hs v hv hd x => ?_⟩
  change |backward M s t f x - backward M v t f x| ≤ ε
  rw [he s, he v]
  apply huδ _ (hmin s hs) _ (hmin v hv) _ x
  apply lt_of_le_of_lt _ hd
  simpa [Real.dist_eq] using abs_min_sub_min_le_max s (t:ℝ) v (t:ℝ)

private theorem liveMean_combination (D : SamplerData d) (g : Fin p → Point d → ℝ)
    (c : Fin p → ℝ) (n : ℕ) (ω : Noise D n) :
    liveMean D n ω 0 (fun x => ∑ i, c i * g i x) = ∑ i, c i * liveMean D n ω 0 (g i) := by
  simp only [liveMean]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem priorVariance_combination (M : Model d) (g : Fin p → Point d → ℝ)
    (hL : ∀ i, MemLp (g i) 2 M.prior) (c : Fin p → ℝ) :
    variance (fun x => ∑ i, c i * g i x) M.prior =
      ∑ i, ∑ j, c i * c j * testCov (fun h => ∫ x, h x ∂M.prior) (g i) (g j) := by
  rw [variance_fun_sum (fun i => (hL i).const_mul (c i))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_eq_sub (hL i) (hL j)]
  simp only [testCov, Pi.mul_apply, mul_assoc]

/-- G2T.37–39 on a physical row. The initial and birth tests are independent choices.
Birth event k+1 is evaluated at its right endpoint and included only when completed. -/
def generalDrivingNoise (M : Model d) (t : ℝ) (g : Point d → ℝ) (U : ℝ → Point d → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * (liveMean M.toSamplerData n ω 0 g - ∫ x, g x ∂M.prior) +
    (∑ k ∈ Finset.range (completed n t), birthInnovation M.toSamplerData n k
      (U (((k+1 : ℕ) : ℝ) / population n)) ω) / Real.sqrt (population n)

/-- Inner product of the initial and innovation arguments of G2T.37–39. -/
def generalDrivingCov (M : Model d) (t : ℝ) (g : Point d → ℝ) (U : ℝ → Point d → ℝ)
    (v : ℝ) (h : Point d → ℝ) (V : ℝ → Point d → ℝ) : ℝ :=
  testCov (fun w => ∫ x, w x ∂M.prior) g h +
    ∫ s in Ioo 0 (min t v), testCov (fluidLiveMean M s) (U s) (V s)

/-- Joint scalar projections with separately prescribed initialization and innovation tests. -/
theorem generalDrivingNoise_projection_clt (M : Model d)
    {H : ℝ} (hH : 0 ≤ H) (t : Fin p → ClockInterval H)
    (g : Fin p → Point d → ℝ) (U : Fin p → ℝ → Point d → ℝ)
    (hg : ∀ i, Measurable (g i)) (bg : ∀ i, ∃ B : ℝ, ∀ x, |g i x| ≤ B)
    (hcurve : ∀ i, (∀ s ∈ Icc 0 H, Measurable (U i s)) ∧
      (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U i s x| ≤ B) ∧ UniformTimeTest H (U i))
    (c : Fin p → ℝ) :
    let q := ∑ i, ∑ j, c i * c j * generalDrivingCov M (t i) (g i) (U i) (t j) (g j) (U j)
    0 ≤ q ∧ TendstoInDistribution (fun n ω => ∑ i, c i * generalDrivingNoise M (t i) (g i) (U i) n ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 q.toNNReal) := by
  let G (x : Point d) := ∑ i, c i * g i x
  have hU i s (hs : s ∈ Icc 0 H) : Measurable (U i s) := (hcurve i).1 s hs
  have uU i : UniformTimeTest H (U i) := (hcurve i).2.2
  choose C hC using fun i => (hcurve i).2.1
  let B := ∑ i, |C i|
  have bU i s (hs : s ∈ Icc 0 H) x : |U i s x| ≤ B := (hC i s hs x).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  have hL i : MemLp (g i) 2 M.prior := by
    obtain ⟨C,hC⟩ := bg i
    exact .of_bound (hg i).aestronglyMeasurable C (ae_of_all _ hC)
  have hG : Measurable G := Finset.measurable_sum _ fun i _ => (hg i).const_mul _
  have hG₂ : MemLp G 2 M.prior := memLp_finsetSum _ fun i _ => (hL i).const_mul _
  let D := M.toSamplerData
  let X n k i := birthInnovation D n k (U i (((k+1 : ℕ) : ℝ) / population n))
  let S (n : ℕ) (ω : Noise D n) (i : Fin p) := ∑ k ∈ Finset.range (completed n (t i)), X n k i ω
  let Y (n : ℕ) (ω : Noise D n) := ∑ i, c i * (S n ω i / Real.sqrt (population n))
  have hY n : AEMeasurable (Y n) (runLaw D n) := Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
    ((eventBirth_clt M hH (U i) (hU i) (bU i) (uU i) (t i)).forall_aemeasurable n).const_mul _
  have hstable (A : (n : ℕ) → Noise D n → ℂ) (hA : ∀ n, Measurable[completedFiltration D n 0] (A n))
      (bA : ∀ n ω, ‖A n ω‖ ≤ 1) (u : ℝ) := finiteEventBirth_charFun M hH t U hU bU uU c A hA bA u
  have h := initial_add_of_birth_factorization D hG hG₂ Y hY
    (finiteEventBirth_variance_nonneg M hH t U hU bU uU c) (fun A hA bA u => by
      have he (n : ℕ) (ω : Noise D n) : u * Y n ω =
          u / Real.sqrt (population n) * ∑ i, c i * S n ω i := by
        simp only [Y, ← mul_div_assoc, ← Finset.sum_div, div_mul_eq_mul_div]
      simpa only [he, S, X, D] using hstable A hA bA u)
  have hinit : (∫ x, G x ∂M.prior) = ∑ i, c i * ∫ x, g i x ∂M.prior := by
    dsimp only [G]
    rw [integral_finsetSum _ fun i _ => ((hL i).integrable (by norm_num)).const_mul _]
    simp only [integral_const_mul]
  have he n (ω : Noise D n) : Real.sqrt (population n) *
      (liveMean D n ω 0 G - ∫ x, G x ∂M.prior) + Y n ω =
        ∑ i, c i * generalDrivingNoise M (t i) (g i) (U i) n ω := by
    rw [hinit, show liveMean D n ω 0 G = _ from liveMean_combination D g c n ω,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    unfold Y
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [generalDrivingNoise, S, X, D]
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
    (finiteEventBirth_variance_nonneg M hH t U hU bU uU c), ?_⟩
  simpa only [he, hv, D] using h

/-- Every linear projection of the initial-plus-birth driving noise at a finite
list of terminal times has the Gaussian variance prescribed by the manuscript. -/
theorem backwardNoise_projection_clt (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ C : ℝ, ∀ x, |g x| ≤ C) → tau M a g = M.massAngularTrace m a g)
    {H : ℝ} (hH : 0 ≤ H) (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) (c : Fin p → ℝ) :
    TendstoInDistribution (fun n ω => ∑ i, c i * backwardNoise M (t i) (f i) n ω)
      atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (∑ i, ∑ j, c i * c j * xiCov M (t i) (f i) (t j) (f j)).toNNReal) := by
  have hcurve i := backward_testCurve_on_horizon M hm hτ (t i) (f i) (hf i) (bf i)
  have h₀ : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, hH⟩
  exact (generalDrivingNoise_projection_clt M hH t (fun i => backward M 0 (t i) (f i))
    (fun i s => backward M s (t i) (f i)) (fun i => (hcurve i).1 0 h₀)
    (fun i => by
      obtain ⟨B,hB⟩ := (hcurve i).2.1
      exact ⟨B,hB 0 h₀⟩) hcurve c).2

end NestedSampling
