module

public import ParticlePlateauWitness
public import PriorMass
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # An independent uniform coordinate for the smooth plane model

The density and the mass of the plane witness depend only on the radius.
In polar coordinates the angle, normalized to one turn, therefore integrates
as an independent uniform variable. The existing mass law identifies the
radial marginal without evaluating a second Gaussian integral. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Real
open scoped ENNReal
namespace ParticleReview.Conull
open Plateau (witness)

private def turn (θ : ℝ) : ℝ := (θ + π) / (2 * π)

private theorem measurable_turn : Measurable turn := by
  unfold turn
  fun_prop

/-- The normalized argument, with the principal branch convention on the slit. -/
def angle (x : Point 2) : ℝ :=
  (Complex.arg (Complex.orthonormalBasisOneI.repr.symm x) + π) / (2 * π)

theorem measurable_angle : Measurable angle :=
  measurable_turn.comp (Complex.measurable_arg.comp
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm.measurable)

private theorem map_turn :
    (volume.restrict (Ioo (-π) π)).map turn =
      ENNReal.ofReal (2 * π) • volume.restrict (Ioo (0 : ℝ) 1) := by
  have hπ : 0 < 2 * π := by positivity
  have hpre : turn ⁻¹' Ioo 0 1 = Ioo (-π) π := by
    ext θ
    simp only [mem_preimage, turn, mem_Ioo, lt_div_iff₀ hπ, div_lt_iff₀ hπ]
    constructor <;> intro h <;> constructor <;> linarith
  have hmap : volume.map turn = ENNReal.ofReal (2 * π) • volume := by
    have he : turn = (fun x : ℝ => x * (2 * π)⁻¹) ∘ (fun x => x + π) := by
      ext θ
      simp [turn, div_eq_mul_inv]
    rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), map_add_right_eq_self,
      Real.map_volume_mul_right (inv_ne_zero hπ.ne'), inv_inv, abs_of_pos hπ]
  rw [← hpre, ← Measure.restrict_map measurable_turn measurableSet_Ioo, hmap,
    Measure.restrict_smul]

private def radialWeight (ρ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ρ * ENNReal.ofReal (exp (-(ρ ^ 2)) / π)

variable (T : ℕ) (hT : 0 < T)

private theorem polar_prior (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f ((witness T hT).mass x, angle x) ∂(witness T hT).prior) =
      ∫⁻ ρ in Ioi (0 : ℝ), radialWeight ρ *
        (ENNReal.ofReal (2 * π) * ∫⁻ u in Ioo (0 : ℝ) 1,
          f ((witness T hT).sublevelCDF (ρ ^ 2), u)) := by
  let M := witness T hT
  let F (p : ℝ × ℝ) := radialWeight p.1 * f (M.sublevelCDF (p.1 ^ 2), turn p.2)
  have hF : Measurable F := by
    have hw : Measurable radialWeight := by unfold radialWeight; fun_prop
    exact (hw.comp measurable_fst).mul (hf.comp
      ((M.measurable_sublevelCDF.comp (measurable_fst.pow_const _)).prodMk
        (measurable_turn.comp measurable_snd)))
  let b := Complex.orthonormalBasisOneI
  calc
    _ = ∫⁻ p in polarCoord.target, F p := by
      erw [lintegral_withDensity_eq_lintegral_mul _
        M.toSamplerData.p_measurable.ennreal_ofReal
        (hf.comp (M.measurable_mass.prodMk measurable_angle)),
        ← b.measurePreserving_repr.lintegral_comp_emb b.measurableEquiv.measurableEmbedding,
        ← Complex.lintegral_comp_polarCoord_symm]
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have he := Complex.polarCoord.right_inv (show p ∈ Complex.polarCoord.target from hp)
      rw [Complex.polarCoord_apply] at he
      have hr := congrArg Prod.fst he
      have ha := congrArg Prod.snd he
      change ‖Complex.polarCoord.symm p‖ = p.1 at hr
      change Complex.arg (Complex.polarCoord.symm p) = p.2 at ha
      change ENNReal.ofReal p.1 *
        (ENNReal.ofReal (exp (-(‖b.repr (Complex.polarCoord.symm p)‖ ^ 2)) / π) *
          f (M.sublevelCDF (‖b.repr (Complex.polarCoord.symm p)‖ ^ 2),
            turn (Complex.arg (b.repr.symm (b.repr (Complex.polarCoord.symm p)))))) = _
      rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map, ha, hr,
        ← mul_assoc]
      rfl
    _ = _ := by
      rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod _ hF.aemeasurable]
      apply lintegral_congr_ae
      refine ae_of_all _ fun ρ => ?_
      let g (u : ℝ) := f (M.sublevelCDF (ρ ^ 2), u)
      have hg : Measurable g := hf.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ θ in Ioo (-π) π, radialWeight ρ * g (turn θ)) = _
      erw [lintegral_const_mul _ (hg.comp measurable_turn), ← lintegral_map hg measurable_turn,
        map_turn, lintegral_smul_measure]
      rfl

/-- A single smooth witness with the requested attempt count supplies
two independent uniform coordinates. The first is exactly its mass. -/
theorem map_mass_angle :
    (witness T hT).prior.map (fun x => ((witness T hT).mass x, angle x)) =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let M := witness T hT
  apply Measure.ext_of_lintegral
  intro f hf
  let g (z : ℝ) := ∫⁻ u in Ioo (0 : ℝ) 1, f (z, u)
  have hg : Measurable g := hf.lintegral_prod_right'
  rw [lintegral_map hf (M.measurable_mass.prodMk measurable_angle),
    lintegral_prod _ hf.aemeasurable]
  change _ = ∫⁻ z in Ioo (0 : ℝ) 1, g z
  rw [← M.map_mass, lintegral_map hg M.measurable_mass]
  have h := polar_prior T hT (fun p => g p.1) (hg.comp measurable_fst)
  simp only [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one] at h
  exact (polar_prior T hT f hf).trans h.symm

end ParticleReview.Conull
