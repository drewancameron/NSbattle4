module

public import ParticleScaleNormal
import all ParticleScaleNormal
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Adaptation B. One-attempt rejection at the matching scale

Any proposal longer than the live diameter fails the strict cut. In
standard coordinates this gives a fixed positive tail probability for
each positive scale, approaching one as the scale multiplier grows. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling Set
namespace ParticleReview
variable {d : ℕ}

private theorem scale_escape_pos (hd : 2 ≤ d) {σ D : ℝ} (hσ : 0 < σ) (hD : 0 < D) :
    0 < ∫ z : Point d, if D < σ * ‖z‖ then (1 : ℝ) else 0 ∂stdGaussian (Point d) := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  let S := {z : Point d | D < σ * ‖z‖}
  have hS : IsOpen S := isOpen_lt continuous_const (continuous_const.mul continuous_norm)
  obtain ⟨z,hz⟩ := exists_norm_eq (Point d) (show 0 ≤ D/σ+1 by positivity)
  have hz' : z ∈ S := (div_lt_iff₀' hσ).mp (hz.symm ▸ lt_add_one (D/σ))
  have hac : (volume : Measure (Point d)) ≪ stdGaussian (Point d) := by
    rw [std_density]
    exact withDensity_absolutelyContinuous' stdDensity_continuous.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (stdDensity_pos y)).ne')
  have he : (fun z : Point d => if D < σ * ‖z‖ then (1:ℝ) else 0) =
      S.indicator (1 : Point d → ℝ) := by
    funext y
    simp [S,indicator]
  rw [he,integral_indicator_one hS.measurableSet]
  exact ENNReal.toReal_pos (fun h => (hS.measure_pos volume ⟨z,hz'⟩).ne' (hac h))
    (measure_ne_top _ _)

private theorem scale_escape_le (M : Model d) {σ D s : ℝ} (hσ : 0 < σ)
    (hd : ∀ x y : Point d, M.mass x < r s → M.mass y < r s →
      ‖x - y‖ ≤ D * Real.exp (-s / (d:ℝ)))
    (x : Point d) (hx : M.mass x < r s) :
    (∫ z : Point d, if D < σ * ‖z‖ then (1:ℝ) else 0 ∂stdGaussian (Point d)) ≤
      1 - ∫ z, massAcceptance M (r s) x (x+z) ∂scaleNormal d σ s := by
  let R := Real.exp (-s / (d:ℝ))
  have hR : 0 < R := Real.exp_pos _
  let T : Point d → Point d := fun z => (σ * R) • z
  let α := fun z => massAcceptance M (r s) x (x+z)
  have ht : Measurable T := by unfold T; fun_prop
  have hm : Measurable α := by
    have hy : Measurable (fun z => x+z) := measurable_const_add _
    exact Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy) measurable_const)
      (measurable_const.min ((M.p_smooth.continuous.measurable.comp hy).div_const _)) measurable_const
  have ha (z) : α (T z) ∈ Icc 0 1 := massAcceptance_mem_Icc ..
  have hi : Integrable (fun z => α (T z)) (stdGaussian (Point d)) :=
    .of_bound (hm.comp ht).aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (ha z).1]; exact (ha z).2)
  change _ ≤ 1 - ∫ z, α z ∂(stdGaussian (Point d)).map T
  rw [integral_map ht.aemeasurable hm.aestronglyMeasurable]
  have he : (1:ℝ) = ∫ _ : Point d, (1:ℝ) ∂stdGaussian (Point d) := by simp
  conv_rhs => rw [he,← integral_sub (integrable_const _) hi]
  apply integral_mono_of_nonneg _ ((integrable_const _).sub hi)
  · refine ae_of_all _ fun z => ?_
    change (if D < σ * ‖z‖ then (1:ℝ) else 0) ≤ 1 - α (T z)
    split
    · rename_i h
      have hlong : D * R < ‖T z‖ := by
        rw [show T z = (σ*R) • z from rfl,norm_smul,Real.norm_eq_abs,
          abs_of_pos (mul_pos hσ hR),mul_right_comm]
        exact mul_lt_mul_of_pos_right h hR
      have ho : ¬ M.mass (x + T z) < r s := fun hy =>
        hlong.not_ge (by simpa using hd (x+T z) x hy hx)
      simp [α,massAcceptance,ho]
    · exact sub_nonneg.mpr (ha z).2
  · exact ae_of_all _ fun z => by dsimp; split <;> simp

/-- Every fixed positive scale gives a positive lower bound on the
single-attempt rejection probability uniformly over late levels and seeds. -/
theorem scaleRejects (M : Model d) {σ : ℝ} (hσ : 0 < σ) :
    ∃ δ ∈ Ioo (0:ℝ) 1, ∀ᶠ s : ℝ in atTop, ∀ x, M.mass x < r s →
      δ ≤ 1 - ∫ z, massAcceptance M (r s) x (x+z) ∂scaleNormal d σ s := by
  obtain ⟨D,hD,h⟩ := scaleDiameter M
  have hp := scale_escape_pos M.dim hσ hD
  refine ⟨min _ (1/2),⟨lt_min hp (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,?_⟩
  filter_upwards [h] with s hs
  exact fun x hx => (min_le_left _ _).trans (scale_escape_le M hσ hs x hx)

/-- Any prescribed rejection floor below one holds for every sufficiently
large fixed scale multiplier, uniformly on all sufficiently late cuts. -/
theorem scaleRejects_large (M : Model d) {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ σ : ℝ in atTop, ∀ᶠ s : ℝ in atTop, ∀ x, M.mass x < r s →
      δ ≤ 1 - ∫ z, massAcceptance M (r s) x (x+z) ∂scaleNormal d σ s := by
  obtain ⟨D,_,h⟩ := scaleDiameter M
  filter_upwards [eventually_gt_atTop 0,
    (scaleNormal_escape M.dim D).eventually (lt_mem_nhds hδ.2)] with σ hσ hesc
  filter_upwards [h] with s hs
  exact fun x hx => hesc.le.trans (scale_escape_le M hσ hs x hx)

end ParticleReview
