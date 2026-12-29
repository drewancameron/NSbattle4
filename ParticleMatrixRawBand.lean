module

public import ParticleScaleGeometry
public import ParticleAdaptiveRawPositive
import all ParticleAdaptiveRawPositive
import Mathlib.Probability.Moments.Variance

/-! # Late spectral bounds for the population survivor covariance

For each nonzero contrast choose the inner subball opposite the projected
mean. Throughout that subball the deviation is at least the subball
radius times the contrast norm. Its conditional mass is bounded below
uniformly over all directions and late times. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling Set Matrix Metric
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology ENNReal
namespace ParticleReview
variable {d : ℕ} (M : Model d)

private theorem opposite_ball (m u : Point d) (hu : u ≠ 0) (b : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ y : Point d, ball y R ⊆ ball m (4*R) ∧
      ∀ x ∈ ball y R, R * ‖u‖ ≤ |⟪x,u⟫ - b| := by
  let w := (2*R) • (‖u‖⁻¹ • u)
  have hw : ‖w‖ = 2*R := by
    unfold w
    rw [norm_smul,norm_smul,Real.norm_eq_abs (‖u‖⁻¹),abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu),Real.norm_eq_abs,
      abs_of_pos (by positivity),mul_one]
  have he : ⟪w,u⟫ = 2*R*‖u‖ := by
    unfold w
    rw [real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hu]
  have hy : ∃ y : Point d, dist y m = 2*R ∧ 2*R*‖u‖ ≤ |⟪y,u⟫ - b| := by
    rcases le_total b ⟪m,u⟫ with h|h
    · refine ⟨m+w,by rw [dist_eq_norm,add_sub_cancel_left,hw],?_⟩
      rw [inner_add_left,he]
      exact le_trans (by linarith) (le_abs_self _)
    · refine ⟨m-w,by rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,hw],?_⟩
      rw [inner_sub_left,he]
      exact le_trans (by linarith) (neg_le_abs _)
  obtain ⟨y,hy,hb⟩ := hy
  refine ⟨y,fun x hx => mem_ball.mpr ?_,?_⟩
  · linarith [dist_triangle x y m,mem_ball.mp hx]
  intro x hx
  have h := (abs_real_inner_le_norm (y-x) u).trans
    (mul_le_mul_of_nonneg_right (show ‖y-x‖ ≤ R by
      rw [← dist_eq_norm,dist_comm]; exact (mem_ball.mp hx).le) (norm_nonneg _))
  rw [inner_sub_left] at h
  have ht := abs_add_le (⟪y,u⟫-⟪x,u⟫) (⟪x,u⟫-b)
  rw [sub_add_sub_cancel] at ht
  linarith

private theorem subball_mass (m : Point d) {a : ℝ} (ha : 0 < a) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ s : ℝ in atTop, ∀ y : Point d,
      ball y (a * Real.exp (-s/d)) ⊆ ball m (4 * (a * Real.exp (-s/d))) →
      ball y (a * Real.exp (-s/d)) ⊆ {x | M.mass x < r s} →
      η ≤ (trimmedLaw M s).real (ball y (a * Real.exp (-s/d))) := by
  let p := M.p m / 2
  have hp : 0 < p := half_pos (M.p_pos m)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp
    (M.p_smooth.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self (M.p_pos m))))
  let v := volume.real (ball (0 : Point d) 1)
  have hv : 0 < v := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).ne' measure_ball_lt_top.ne
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) M.dim
  have ht : Tendsto (fun s : ℝ => Real.exp (-s / (d:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (Nat.cast_pos.mpr hd))
  refine ⟨p * v * a^d,by positivity,?_⟩
  filter_upwards [((ht.const_mul a).const_mul 4).eventually
    (gt_mem_nhds (by simpa using hε : 4 * (a * 0) < ε))] with s hs
  intro y hy hc
  let R := a * Real.exp (-s/d)
  have hR : 0 < R := by unfold R; positivity
  have hr : 0 < r s := Real.exp_pos _
  have hvol : volume.real (ball y R) = v * R ^ d := by
    rw [measureReal_def,Measure.addHaar_ball_of_pos volume _ hR,
      finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hR.le _),
      mul_comm]
    rfl
  have hπ : M.prior.real (ball y R) = ∫ x in ball y R, M.p x := by
    change (volume.withDensity (fun x => ENNReal.ofReal (M.p x))).real (ball y R) = _
    rw [withDensity_real_apply _ measurableSet_ball,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => (M.p_pos x).le) M.p_smooth.continuous.aestronglyMeasurable]
  have hl : p * volume.real (ball y R) ≤ M.prior.real (ball y R) := by
    rw [hπ]
    exact setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne
      (fun x hx => (show p < M.p x from he ((mem_ball.mp (hy hx)).trans hs)).le)
      M.integrable_priorDensity.integrableOn
  rw [hvol,show R = a * Real.exp (-s/d) from rfl,mul_pow,scale_exp_pow hd] at hl
  rw [measureReal_def,trimmedLaw,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le),Measure.restrict_apply measurableSet_ball,
    inter_eq_self_of_subset_left hc,← measureReal_def,le_inv_mul_iff₀ hr]
  exact le_trans (le_of_eq (by ring)) hl

/-- Two constants bound the population covariance after rescaling, uniformly
over late times. Both are independent of the number of attempts. -/
theorem oracleCov_lateBand :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ s : ℝ in atTop,
      (Real.exp (-2*s/d) * c) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ oracleCov M s ∧
      oracleCov M s ≤ (Real.exp (-2*s/d) * C) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  obtain ⟨a,A,ha,hA,h⟩ := scaleBalls M hm
  obtain ⟨η,hη,hp⟩ := subball_mass M m (show 0 < a/4 by positivity)
  let c := η * (a/4)^2
  have hc : 0 < c := by unfold c; positivity
  let C := max c (A^2)
  have hC : c ≤ C := le_max_left _ _
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h,hp,eventually_ge_atTop 0] with s hs hp hs0
  let := trimmedLaw_probability M hs0
  let L := Real.exp (-s / (d:ℝ))
  have hL : 0 < L := Real.exp_pos _
  have he : Real.exp (-2*s/d) = L^2 := by
    unfold L
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have hv (v : Fin d → ℝ) :
      L^2 * c * (v ⬝ᵥ v) ≤ v ⬝ᵥ oracleCov M s *ᵥ v ∧
      v ⬝ᵥ oracleCov M s *ᵥ v ≤ L^2 * C * (v ⬝ᵥ v) := by
    let u : Point d := WithLp.toLp 2 v
    let f := fun x : Point d => ⟪x,u⟫
    have hf : f = fun x : Point d => ∑ i, v i * x i := by
      funext x
      simp only [f,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
      rfl
    have hi : MemLp f 2 (trimmedLaw M s) := by
      rw [hf]
      exact memLp_finsetSum _ fun i _ => (trimmedLaw_coord_memLp M s i).const_mul _
    have hq : v ⬝ᵥ v = ‖u‖^2 := by
      rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rw [oracleCov_quadratic M hs0,← hf,hq]
    constructor
    · by_cases hu : u = 0
      · simp [hu]
      let R := a/4 * L
      have hR : 0 < R := by unfold R; positivity
      obtain ⟨y,hy,hb⟩ := opposite_ball m u hu (∫ x, f x ∂trimmedLaw M s) hR
      have ht : ball y R ⊆ {x | M.mass x < r s} := by
        apply hy.trans
        rw [show 4*R = a * L by unfold R; ring]
        exact hs.1
      have hηy := hp y hy ht
      let g := fun x => (f x - ∫ z, f z ∂trimmedLaw M s)^2
      have hg : Integrable g (trimmedLaw M s) :=
        (hi.sub (memLp_const _)).integrable_sq
      rw [variance_eq_integral hi.aemeasurable]
      calc
        _ = (R * ‖u‖)^2 * η := by unfold R c; ring
        _ ≤ (R * ‖u‖)^2 * (trimmedLaw M s).real (ball y R) :=
          mul_le_mul_of_nonneg_left hηy (sq_nonneg _)
        _ ≤ ∫ x in ball y R, g x ∂trimmedLaw M s := by
          refine setIntegral_ge_of_const_le_real measurableSet_ball (measure_ne_top _ _)
            (fun x hx => ?_) hg.integrableOn
          simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) (hb x hx) 2
        _ ≤ _ := setIntegral_le_integral hg (ae_of_all _ fun x => sq_nonneg _)
    · have hb : ∀ᵐ x ∂trimmedLaw M s,
          f x ∈ Icc (f m - A*L*‖u‖) (f m + A*L*‖u‖) := by
        unfold trimmedLaw
        apply (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr
          (inv_pos.mpr (show 0 < r s from Real.exp_pos _))).ne').mpr
        filter_upwards [ae_restrict_mem (measurableSet_lt M.measurable_mass measurable_const)]
          with x hx
        have hx' := mem_closedBall.mp (hs.2 hx)
        rw [dist_eq_norm] at hx'
        have hxu := (abs_real_inner_le_norm (x-m) u).trans
          (mul_le_mul_of_nonneg_right hx' (norm_nonneg _))
        rw [inner_sub_left,abs_le] at hxu
        change f x - f m ∈ Icc (-(A*L*‖u‖)) (A*L*‖u‖) at hxu
        constructor <;> linarith [hxu.1,hxu.2]
      refine (variance_le_sq_of_bounded hb hi.aemeasurable).trans ?_
      calc
        _ = L^2 * A^2 * ‖u‖^2 := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
  rw [he,Matrix.le_iff,Matrix.le_iff,posSemidef_iff_dotProduct_mulVec,
    posSemidef_iff_dotProduct_mulVec]
  have hc' := (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul
    (show 0 ≤ L^2*c by positivity)
  have hC' := (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul
    (mul_nonneg (sq_nonneg L) (hc.le.trans hC))
  refine ⟨⟨(oracleCov_isHermitian M s).sub hc'.isHermitian,fun v => ?_⟩,
    ⟨hC'.isHermitian.sub (oracleCov_isHermitian M s),fun v => ?_⟩⟩
  · rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,sub_nonneg]
    exact (hv v).1
  · rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,sub_nonneg]
    exact (hv v).2

end ParticleReview
