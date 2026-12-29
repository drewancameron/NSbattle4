module

public import ParticleTimeEnergyShellProjection

/-! # Thin shells of one squared linear coordinate

On the shell, the absolute value of the coordinate lies within w/√e
of √e. Two intervals for the projected Gaussian cover both signs.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
open scoped RealInnerProductSpace
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem energy_coordinate_dist {t e w : ℝ} (he : 0 < e)
    (ht : t^2 ∈ Icc (e-w) (e+w)) :
    abs (|t|-√e) ≤ w/√e := by
  rw [le_div_iff₀ (sqrt_pos.mpr he)]
  refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg t))
    (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (add_nonneg (abs_nonneg t) (sqrt_nonneg e)),← abs_mul,
    mul_comm,← sq_sub_sq,sq_abs,sq_sqrt he.le,abs_le]
  exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

/-- A squared nonzero linear coordinate has shell decay with exponent
one on the scale √e, uniformly over the seed. -/
theorem time_energy_coordinate_shell {f : Point d →L[ℝ] ℝ} (hf : f ≠ 0) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ (e w : ℝ), 1 ≤ e → 1 ≤ w → w ≤ e/2 →
      ∀ x : Point d, M.proposal.real {g | (f (x+g))^2 ∈ Icc (e-w) (e+w)} ≤
        C*w/(Real.sqrt e)^b := by
  let u := (InnerProductSpace.toDual ℝ (Point d)).symm f
  have hu : 0 < ‖u‖ := by
    unfold u
    rw [LinearIsometryEquiv.norm_map]
    exact norm_pos_iff.mpr hf
  have hfg (g : Point d) : ⟪u,g⟫ = f g := InnerProductSpace.toDual_symm_apply
  obtain ⟨C,hC,h⟩ := time_energy_projection M
  refine ⟨4*C/‖u‖,1,by positivity,one_pos,?_⟩
  intro e w he hw _ x
  have he' := zero_lt_one.trans_le he
  have hw' := zero_lt_one.trans_le hw
  let δ := w/√e
  have hδ : 0 < δ := by unfold δ; positivity
  let A (v : ℝ) := {g | ⟪u,g⟫ ∈ Icc (v-f x-δ) (v-f x+δ)}
  have hA (v : ℝ) : M.proposal.real (A v) ≤ C * (2*δ) / ‖u‖ := by
    refine (h u hu (v-f x-δ) (v-f x+δ) (by linarith only [hδ])).trans_eq ?_
    ring
  have hs : {g | (f (x+g))^2 ∈ Icc (e-w) (e+w)} ⊆ A (√e) ∪ A (-√e) := by
    intro g hg
    have hh := abs_le.mp (energy_coordinate_dist he' hg)
    change -δ ≤ |f (x+g)|-√e ∧ |f (x+g)|-√e ≤ δ at hh
    rw [map_add] at hh
    rcases le_total 0 (f x+f g) with hsg|hsg
    · left
      rw [abs_of_nonneg hsg] at hh
      unfold A
      rw [mem_ofPred_eq,hfg]
      constructor <;> linarith only [hh.1,hh.2]
    · right
      rw [abs_of_nonpos hsg] at hh
      unfold A
      rw [mem_ofPred_eq,hfg]
      constructor <;> linarith only [hh.1,hh.2]
  refine (measureReal_mono hs).trans ((measureReal_union_le ..).trans
    ((add_le_add (hA _) (hA _)).trans_eq ?_))
  rw [rpow_one]
  unfold δ
  ring

end ParticleReview.Shrinking
