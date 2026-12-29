module

public import ParticleMatrixRawBand
import all ParticleMatrixRawBand
public import ParticleAdaptiveRevealedGap
public import ParticleAdaptiveFit
import InitialMomentBounds

/-! # A lower covariance bound from surviving initial labels

The initial cloud puts a fixed positive fraction of its labels in every
member of a finite family of balls, except with probability smaller than
any fixed inverse power of the population. While the current maximum
stays above a fixed threshold these labels remain among the survivors.
The family covers all possible contrast directions and empirical means. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling Set Matrix Metric
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology ENNReal
namespace ParticleReview
variable {d n : ℕ} (M : Model d)

private theorem initial_ball_tail (y : Point d) {R : ℝ} (hR : 0 < R) (D : ℕ) :
    ∃ C : ℝ, ∀ n, (runLaw M.toSamplerData n).real
      {ω | liveMean M.toSamplerData n ω 0 ((ball y R).indicator 1) <
        M.prior.real (ball y R)/2} ≤ C / population n ^ D := by
  let p := M.prior.real (ball y R)
  have hp : 0 < p := ENNReal.toReal_pos
    (isOpen_ball.measure_pos M.prior (nonempty_ball.mpr hR)).ne' (measure_ne_top _ _)
  let f := (ball y R).indicator (1 : Point d → ℝ)
  have hb (x) : f x ∈ Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ ball y R <;> simp [f,hx]
  obtain ⟨B,hB⟩ := initial_liveMean_moment_bound M.toSamplerData
    (measurable_one.indicator measurableSet_ball) hb (2*D)
  refine ⟨B / (p/2)^(2*D),fun n => ?_⟩
  obtain ⟨hi,hb⟩ := hB n
  have hN : 0 < population n := by unfold population; positivity
  have hm := (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => pow_nonneg (abs_nonneg _) _) hi
    ((Real.sqrt (population n) * (p/2))^(2*D))).trans hb
  have ht : (Real.sqrt (population n) * (p/2))^(2*D) = (p/2)^(2*D) * population n ^ D := by
    rw [mul_pow,pow_mul (Real.sqrt _),Real.sq_sqrt hN.le,mul_comm]
  rw [ht] at hm
  rw [div_div]
  refine le_trans (measureReal_mono ?_) ((le_div_iff₀' (by positivity)).mpr hm)
  intro ω hω
  change liveMean M.toSamplerData n ω 0 f < p/2 at hω
  simp only [mem_ofPred_eq,integral_indicator_one measurableSet_ball,← ht]
  change _ ≤ |Real.sqrt (population n) * (liveMean M.toSamplerData n ω 0 f - p)| ^ (2*D)
  apply pow_le_pow_left₀ (by positivity)
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact le_trans (by linarith) (neg_le_abs _)

private theorem empirical_quadratic (X : Fin (n+1) → Point d) (v : Fin d → ℝ) :
    v ⬝ᵥ empiricalCov X *ᵥ v =
      (∑ j, (⟪X j,WithLp.toLp 2 v⟫ - v ⬝ᵥ survivorCenter X)^2) / ((n:ℝ)+1) := by
  let Z : Matrix (Fin (n+1)) (Fin d) ℝ := Matrix.of fun j i => X j i - survivorCenter X i
  have he : empiricalCov X = ((n:ℝ)+1)⁻¹ • (Z.conjTranspose * Z) := by
    ext i j
    simp only [empiricalCov,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
      Matrix.conjTranspose_apply,star_trivial,Z,div_eq_inv_mul]
  rw [he,smul_mulVec,dotProduct_smul,smul_eq_mul,← mulVec_mulVec,dotProduct_mulVec,
    ← star_trivial v,← star_mulVec,star_trivial,star_trivial,← div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hj : (Z *ᵥ v) j = ⟪X j,WithLp.toLp 2 v⟫ - v ⬝ᵥ survivorCenter X := by
    change ((X j).ofLp - survivorCenter X) ⬝ᵥ v = _
    rw [sub_dotProduct,dotProduct_comm,dotProduct_comm (survivorCenter X),
      EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rw [hj,sq]

private theorem survivor_sum (S : AdaptiveRule M) (ω : Noise M.toSamplerData n)
    (k : ℕ) (U : Set (Point d)) (hU : U ⊆ {x | M.mass x < S.currentMass n ω k}) :
    let X := S.live n ω k
    let i := victim M.toSamplerData X (ω.2 k).1
    liveMean M.toSamplerData n ω 0 (U.indicator 1) * population n ≤
      ∑ j, U.indicator (1 : Point d → ℝ) (X (i.succAbove j)) := by
  intro X i
  let f := U.indicator (1 : Point d → ℝ)
  have hdel : M.mass (X i) = S.currentMass n ω k := S.mass_deleted_succ n ω k
  have hi : X i ∉ U := fun h => (show M.mass (X i) < _ from hU h).ne hdel
  change ((∑ j, f (ω.1 j)) / ((n:ℝ)+2)) * ((n:ℝ)+2) ≤ _
  rw [div_mul_cancel₀ _ (by positivity)]
  have he : (∑ j, f (X j)) = ∑ j, f (X (i.succAbove j)) := by
    rw [Fin.sum_univ_succAbove (fun j => f (X j)) i,show f (X i) = 0 from
      indicator_of_notMem hi _,zero_add]
  refine le_trans ?_ he.le
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : ω.1 j ∈ U
  · have hl := S.live_eq_initial_of_mass_lt_revealed n ω k j
      ((show M.mass (ω.1 j) < _ from hU hj).trans_le
        ((S.revealedMass_succ n ω k).symm.le.trans
          (S.antitone_revealedMass n ω (Nat.le_succ k))))
    exact le_of_eq (congrArg f hl.symm)
  · simp only [f,indicator_of_notMem hj]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

private theorem empirical_lower {κ η R : ℝ} (hκ : 0 < κ) (hη : 0 < η) (hR : 0 < R)
    (X : Fin (n+1) → Point d)
    (h : ∀ u : Point d, u ≠ 0 → ∀ b : ℝ, ∃ U : Set (Point d),
      η * population n ≤ ∑ j, U.indicator (1 : Point d → ℝ) (X j) ∧
      ∀ x ∈ U, R * ‖u‖ ≤ |⟪x,u⟫ - b|) :
    (κ * η * R^2) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ κ • empiricalCov X := by
  rw [Matrix.le_iff,posSemidef_iff_dotProduct_mulVec]
  refine ⟨((empiricalCov_posSemidef X).smul hκ.le).isHermitian.sub
    (Matrix.PosSemidef.one.smul (show 0 ≤ κ * η * R^2 by positivity)).isHermitian,?_⟩
  intro v
  rw [star_trivial,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,sub_nonneg,empirical_quadratic]
  let u : Point d := WithLp.toLp 2 v
  have hq : v ⬝ᵥ v = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rw [hq]
  by_cases hu : u = 0
  · rw [hu,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  obtain ⟨U,hs,hb⟩ := h u hu (v ⬝ᵥ survivorCenter X)
  rw [mul_assoc κ, mul_assoc κ]
  apply mul_le_mul_of_nonneg_left _ hκ.le
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = η * ((n:ℝ)+1) * (R * ‖u‖)^2 := by ring
    _ ≤ (∑ j, U.indicator (1 : Point d → ℝ) (X j)) * (R * ‖u‖)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact le_trans (mul_le_mul_of_nonneg_left (by unfold population; linarith) hη.le) hs
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : X j ∈ U
      · rw [indicator_of_mem hj,Pi.one_apply,one_mul]
        simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) (hb (X j) hj) 2
      · rw [indicator_of_notMem hj,zero_mul]
        exact sq_nonneg _

private theorem inside_cover {q : ℝ} (hq : 0 < q) :
    ∃ R : ℝ, 0 < R ∧ ∃ F : Finset (Point d), F.Nonempty ∧
      ∀ u : Point d, u ≠ 0 → ∀ b : ℝ, ∃ y ∈ F,
        ball y (R/2) ⊆ {x | M.mass x < q} ∧
        ∀ x ∈ ball y (R/2), R * ‖u‖ ≤ |⟪x,u⟫ - b| := by
  classical
  obtain ⟨m,hm⟩ := M.minimum_zero
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp
    (M.continuous_mass.continuousAt.eventually (gt_mem_nhds
      (show M.mass m < q by rw [(M.mass_eq_zero_iff m).mpr hm]; exact hq)))
  let R := ε/4
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨A,_,hf,hcov⟩ := (isCompact_closedBall m ε).finite_cover_balls (half_pos hR)
  obtain ⟨z,hz,_⟩ := mem_iUnion₂.mp (hcov (mem_closedBall_self hε.le))
  refine ⟨R,hR,hf.toFinset,⟨z,hf.mem_toFinset.mpr hz⟩,?_⟩
  intro u hu b
  obtain ⟨x,hx,hb⟩ := opposite_ball m u hu b hR
  rw [show 4*R = ε by unfold R; ring] at hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov (ball_subset_closedBall (hx (mem_ball_self hR))))
  have hsub : ball y (R/2) ⊆ ball x R := by
    intro t ht
    apply mem_ball.mpr
    linarith [mem_ball.mp ht,mem_ball.mp hxy,dist_triangle_right t x y]
  exact ⟨y,hf.mem_toFinset.mpr hy,fun t ht => he (mem_ball.mp (hx (hsub ht))),
    fun t ht => hb t (hsub ht)⟩

/-- For every rule, control all survivor fits before births 1 through K+1
on rows whose current mass after K replacements is at least q. The floor
is chosen before the rule, the power, the population and the last index. -/
theorem survivor_floor_tail {q κ : ℝ} (hq : 0 < q) (hκ : 0 < κ) :
    ∃ m : ℝ, 0 < m ∧ ∀ D : ℕ, ∃ C : ℝ, ∀ (S : AdaptiveRule M) (n K : ℕ),
      (runLaw M.toSamplerData n).real {ω | q ≤ S.currentMass n ω K ∧ ∃ k ≤ K,
        let X := S.live n ω k
        let i := victim M.toSamplerData X (ω.2 k).1
        ¬ m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ κ • empiricalCov (X ∘ i.succAbove)} ≤
      C / population n ^ D := by
  classical
  obtain ⟨R,hR,F,hF,hcover⟩ := inside_cover M hq
  let p := fun y => M.prior.real (ball y (R/2))/2
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image F p hF
  have hη : 0 < p z := half_pos (ENNReal.toReal_pos
    (isOpen_ball.measure_pos M.prior (nonempty_ball.mpr (half_pos hR))).ne' (measure_ne_top _ _))
  refine ⟨κ * p z * R^2,by positivity,fun D => ?_⟩
  choose C hC using fun y => initial_ball_tail M y (half_pos hR) D
  refine ⟨∑ y ∈ F, C y,fun S n K => ?_⟩
  let bad := fun y => {ω | liveMean M.toSamplerData n ω 0 ((ball y (R/2)).indicator 1) < p y}
  rw [Finset.sum_div]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_biUnion_finset_le F bad).trans
    (Finset.sum_le_sum fun y _ => hC y n))
  rintro ω ⟨hqK,k,hk,hbad⟩
  by_contra h
  apply hbad
  apply empirical_lower hκ hη hR
  intro u hu b
  obtain ⟨y,hy,hsub,hb⟩ := hcover u hu b
  have hgood : p y ≤ liveMean M.toSamplerData n ω 0 ((ball y (R/2)).indicator 1) :=
    le_of_not_gt fun hlt => h (mem_iUnion₂.mpr ⟨y,hy,hlt⟩)
  refine ⟨ball y (R/2),?_,hb⟩
  refine le_trans (mul_le_mul_of_nonneg_right ((hmin y hy).trans hgood)
    (show 0 ≤ population n by unfold population; positivity))
    (survivor_sum M S ω k _ ?_)
  exact fun x hx => (show M.mass x < q from hsub hx).trans_le
    (hqK.trans (S.antitone_currentMass n ω hk))

end ParticleReview
