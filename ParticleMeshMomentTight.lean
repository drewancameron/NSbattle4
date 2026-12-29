module

public import ParticleMeshHitTransfer
import StoppingMeasurability
import RefreshGaussianRows

/-! # Tightness of live rank moments at the mesh index

A bound on the largest rank bounds the entire empirical moment,
including all repeated labels and the case of an exponent of zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem meshMoment_measurable (p : ℝ) (n k : ℕ) :
    Measurable (fun ω => meshMoment M p n ω k) :=
  measurable_liveMean _ _ _ ((M.measurable_mass.const_mul _).pow_const _)

theorem meshMoment_tight (u : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real
      {ω | R ≤ |meshMoment M p n ω (meshIndex u n)|} ≤ ε := by
  intro ε he
  obtain ⟨A,hA,h⟩ := gaussian_mesh_cutoff_population M u he
  refine ⟨A^p+1,?_⟩
  filter_upwards [h] with n hn
  refine le_trans (measureReal_mono ?_) hn
  intro ω hω
  let k := meshIndex u n
  let S := RefreshSchedule.gaussian M
  let f := fun x => (population n * M.mass x)^p
  have hN : 0 < population n := by unfold population; positivity
  change A/population n ≤ S.currentMass n ω k
  by_contra! hq
  have hb (i) : |f (S.live n ω k i)| ≤ A^p := by
    have hx := (S.mass_live_le_currentMass n ω k i).trans_lt hq
    have hh : 0 ≤ population n * M.mass (S.live n ω k i) :=
      mul_nonneg hN.le ENNReal.toReal_nonneg
    rw [abs_of_nonneg (Real.rpow_nonneg hh p)]
    exact Real.rpow_le_rpow hh ((lt_div_iff₀' hN).mp hx).le hp
  have hu : |S.liveMean n ω k f| ≤ A^p := by
    rw [RefreshSchedule.liveMean,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2)]
    apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun i _ => hb i)) hN.le).trans_eq
    simp [Label,population,show (n:ℝ)+2 ≠ 0 by positivity]
  rw [RefreshSchedule.gaussian_liveMean] at hu
  exact (lt_add_one _).not_ge (le_trans hω hu)

end ParticleReview.Shrinking
