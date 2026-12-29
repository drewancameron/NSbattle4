module

public import ParticleTimeEnergyShellProjection
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # A uniform Gaussian proposal bound in thin quadratic shells

Write R for the fourth root of the central energy. Outside the event
8a‖g‖² ≥ R, the seed must be at distance at least √(e/(8a)) from
the centre. The squared-norm identity then puts the projection of the
increment into a short interval. The Gaussian second moment controls
the discarded increments at the same order.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real NestedSampling
open scoped RealInnerProductSpace
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {a : ℝ}

private theorem energy_shell_inner {R e w : ℝ} (ha : 0 < a) (hR : R ≤ e) (hw : w ≤ e/2)
    {y g : Point d} (hg : a * ‖y+g‖^2 ∈ Icc (e-w) (e+w)) (hs : 8*a*‖g‖^2 ≤ R) :
    √e ≤ √(8*a) * ‖y‖ ∧
    ⟪y,g⟫ ∈ Icc ((e-w-a*‖y‖^2-R)/(2*a)) ((e+w-a*‖y‖^2)/(2*a)) := by
  constructor
  · have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le y g) 2
    have h' : ‖y+g‖^2 ≤ 2 * ‖y‖^2 + 2 * ‖g‖^2 := by
      nlinarith only [h,sq_nonneg (‖y‖-‖g‖)]
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith only [hR,hs,hw,hg.1,mul_le_mul_of_nonneg_left h' ha.le]⟩
  · rw [norm_add_sq_real] at hg
    have hn : 0 ≤ a*‖g‖^2 := by positivity
    exact ⟨(div_le_iff₀ (by positivity)).mpr (by linarith only [hg.1,hs,hn]),
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hg.2,hn])⟩

private theorem energy_shell_local (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ (e w R : ℝ), 1 ≤ R → R ≤ e → R^2 = √e →
      1 ≤ w → w ≤ e/2 → ∀ y : Point d,
      M.proposal.real {g | a * ‖y+g‖^2 ∈ Icc (e-w) (e+w) ∧ 8*a*‖g‖^2 ≤ R} ≤ D*w/R := by
  obtain ⟨C,hC,h⟩ := time_energy_projection M
  refine ⟨C * (2/a) * √(8*a),by positivity,?_⟩
  intro e w R hR hRe he hw hw' y
  have hR' := zero_lt_one.trans_le hR
  have hw₀ := zero_lt_one.trans_le hw
  let S := {g | a * ‖y+g‖^2 ∈ Icc (e-w) (e+w) ∧ 8*a*‖g‖^2 ≤ R}
  change M.proposal.real S ≤ _
  rcases S.eq_empty_or_nonempty with hs|⟨g,hg⟩
  · rw [hs,measureReal_empty]
    positivity
  have hy := (energy_shell_inner ha hRe hw' hg.1 hg.2).1
  rw [← he] at hy
  have hyp : 0 < ‖y‖ := pos_of_mul_pos_right ((sq_pos_of_pos hR').trans_le hy) (by positivity)
  let l := (e-w-a*‖y‖^2-R)/(2*a)
  let r := (e+w-a*‖y‖^2)/(2*a)
  have hl : l ≤ r := div_le_div_of_nonneg_right (by linarith only [hw,hR]) (by positivity)
  have hb : r-l ≤ (2/a)*w*R := by
    unfold r l
    rw [← sub_div,div_le_iff₀ (by positivity),show 2/a*w*R*(2*a) = 4*w*R by field_simp; ring]
    linarith only [hw,hR,mul_le_mul_of_nonneg_left hR hw₀.le,mul_le_mul_of_nonneg_right hw hR'.le]
  have hm : S ⊆ {g | ⟪y,g⟫ ∈ Icc l r} :=
    fun _ hg => (energy_shell_inner ha hRe hw' hg.1 hg.2).2
  refine (measureReal_mono hm).trans ((h y hyp l r hl).trans ?_)
  rw [div_le_div_iff₀ hyp hR']
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC.le) hR'.le).trans ?_
  convert mul_le_mul_of_nonneg_left hy (show 0 ≤ C*(2/a)*w by positivity) using 1 <;> ring

/-- For each centre and positive definite proposal covariance, the
bound is uniform over the seed. The decay exponent on √e is one half. -/
theorem time_energy_shell_half (ha : 0 < a) (z : Point d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e w : ℝ), 1 ≤ e → 1 ≤ w → w ≤ e/2 →
      ∀ x : Point d, M.proposal.real {g | a * ‖x + g - z‖^2 ∈ Icc (e-w) (e+w)} ≤
        C*w/(Real.sqrt e)^(1/2:ℝ) := by
  obtain ⟨D,hD,hl⟩ := energy_shell_local M ha
  let f (g : Point d) := 8*a*‖g‖^2
  have hn (g) : 0 ≤ f g := by unfold f; positivity
  have hg : MemLp id 2 M.proposal := by
    change MemLp id 2 (multivariateGaussian (0 : Point d) M.S)
    exact IsGaussian.memLp_two_id
  have hh : MemLp id ((2:ℕ) : ENNReal) M.proposal := by simpa using hg
  have hgi := hh.integrable_norm_pow (by decide)
  have hi : Integrable f M.proposal := hgi.const_mul (8*a)
  let B := ∫ g, f g ∂M.proposal
  have hB : 0 ≤ B := integral_nonneg hn
  refine ⟨D+B,by positivity,?_⟩
  intro e w he hw hw' x
  let R := √(√e)
  have hR : 1 ≤ R := one_le_sqrt.mpr (one_le_sqrt.mpr he)
  have he' : R^2 = √e := sq_sqrt (sqrt_nonneg _)
  have hRe : R ≤ e := by
    refine (le_self_pow₀ hR (by decide : 2 ≠ 0)).trans ?_
    rw [he',sqrt_le_iff]
    exact ⟨zero_le_one.trans he,le_self_pow₀ he (by decide)⟩
  have hb : M.proposal.real {g | R ≤ f g} ≤ B/R :=
    (le_div_iff₀' (zero_lt_one.trans_le hR)).mpr
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi R)
  have hsub : {g | a * ‖x + g - z‖^2 ∈ Icc (e-w) (e+w)} ⊆
      {g | a * ‖x-z+g‖^2 ∈ Icc (e-w) (e+w) ∧ 8*a*‖g‖^2 ≤ R} ∪ {g | R ≤ f g} := by
    intro g hg
    rcases le_total (f g) R with h|h
    · rw [mem_ofPred_eq,add_sub_right_comm] at hg
      exact Or.inl ⟨hg,h⟩
    exact Or.inr h
  refine (measureReal_mono hsub).trans ((measureReal_union_le ..).trans
    ((add_le_add (hl e w R hR hRe he' hw hw' (x-z)) hb).trans ?_))
  rw [← Real.sqrt_eq_rpow,← add_div,add_mul]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (le_mul_of_one_le_right hB hw))
    (sqrt_nonneg _)

/-- A positive exponent version for estimates that only need polynomial decay. -/
theorem time_energy_shell (ha : 0 < a) (z : Point d) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ (e w : ℝ), 1 ≤ e → 1 ≤ w → w ≤ e/2 →
      ∀ x : Point d, M.proposal.real {g | a * ‖x + g - z‖^2 ∈ Icc (e-w) (e+w)} ≤
        C*w/(Real.sqrt e)^b := by
  obtain ⟨C,hC,h⟩ := time_energy_shell_half M ha z
  exact ⟨C,1/2,hC,by norm_num,h⟩

end ParticleReview.Shrinking
