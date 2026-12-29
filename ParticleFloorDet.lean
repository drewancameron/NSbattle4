module

public import ParticleAdaptiveMesh

/-! # A large covariance forces a large determinant above a fixed floor -/

@[expose] public section
noncomputable section
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview

theorem floor_det_lower {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {m R : ℝ}
    (hm : 0 < m) (hb : m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B)
    (hr : 0 ≤ R) (hu : R < ‖B‖) :
    R * m^(d-1) ≤ B.det := by
  have h := (posDef_of_scalar_lower hm hb).isHermitian
  have hl : ∀ x ∈ spectrum ℝ B, m ≤ x := by
    rwa [← algebraMap_le_iff_le_spectrum h.isSelfAdjoint,Algebra.algebraMap_eq_smul_one]
  have he (i) : m ≤ h.eigenvalues i := hl _ (h.eigenvalues_mem_spectrum_real i)
  obtain ⟨i,hi⟩ : ∃ i, R < h.eigenvalues i := by
    by_contra! H
    apply hu.not_ge
    rw [← cfc_id' ℝ B h.isSelfAdjoint]
    apply norm_cfc_le hr
    intro x hx
    rw [h.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i,rfl⟩ := hx
    exact (Real.norm_of_nonneg (hm.le.trans (he i))).trans_le (H i)
  rw [h.det_eq_prod_eigenvalues,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  refine mul_le_mul hi.le ?_ (by positivity) (hm.le.trans (he i))
  simpa using Finset.prod_le_prod₀ (s := Finset.univ.erase i)
    (f := fun _ => m) (g := h.eigenvalues) (fun _ _ => hm.le) (fun j _ => he j)

theorem floor_power_mesh {θ : ℝ} (ht : 0 < θ) :
    ∃ n : ℕ, ∀ x : ℝ, 1 ≤ x →
      (Real.sqrt (x^n))⁻¹ ^ θ ≤ Real.sqrt (1/x) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (1/θ)
  refine ⟨n,fun x hx => ?_⟩
  have hp : 0 < x := by linarith
  rw [Real.inv_rpow (by positivity),one_div,Real.sqrt_inv,Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul hp.le,← Real.rpow_mul hp.le,Real.sqrt_eq_rpow]
  exact (inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hx
    (by nlinarith [(div_le_iff₀ ht).mp hn])))

end ParticleReview
