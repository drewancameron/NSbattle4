module

public import ParticleMeshHitPeak
public import ParticleLatePeakGeometry
public import AngularTrace

/-! # The peak coefficient from the small-energy sublevel limit

On the energy scale `v = 2ρ²` the likelihood deficit is `1 - exp (-(ρ²)^b)`
and the prior mass is `sublevelCDF (2ρ²)`. A limit `B > 0` of
`sublevelCDF (2ρ²) / ρ^d` at zero therefore gives the rank asymptotic
`(1 - likelihoodMass z) / z^p → B^(-p)` with `p = 2b/d`. Every small
positive mass is attained by the intermediate value theorem. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The likelihood in the mass coordinate along the energy scale `2ρ²`. -/
theorem likelihoodMass_sublevel (ρ : ℝ) :
    M.likelihoodMass (M.sublevelCDF (2 * ρ^2)) = exp (-((ρ^2) ^ M.b)) := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
  obtain ⟨m, hm⟩ := M.minimum_zero
  obtain ⟨w, hw⟩ := exists_norm_eq (Point d) (zero_le_one : (0:ℝ) ≤ 1)
  let W : sphere (0 : Point d) 1 := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  have hv : (0:ℝ) ≤ 2 * ρ^2 := by positivity
  have h := M.likelihoodMass_mass (M.shellPoint m (2 * ρ^2) W)
  rw [M.mass_shellPoint hm hv W, Model.likelihood, M.potential_shellPoint hm hv W,
    show 2 * ρ^2 / 2 = ρ^2 by ring] at h
  exact h

/-- The deficit against the mass power, both written on the radius scale. -/
theorem sublevel_deficit_ratio {B : ℝ} (hB : 0 < B)
    (h : Tendsto (fun r : ℝ => M.sublevelCDF (2 * r^2) / r^d) (𝓝[>] 0) (𝓝 B)) :
    Tendsto (fun ρ : ℝ => (1 - exp (-((ρ^2) ^ M.b))) /
      M.sublevelCDF (2 * ρ^2) ^ peakExponent M) (𝓝[>] 0) (𝓝 (B ^ (-peakExponent M))) := by
  have hd : (d:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)).ne'
  have hc : Continuous (fun ρ : ℝ => -((ρ^2) ^ M.b)) :=
    ((continuous_pow 2).rpow_const fun _ => Or.inr M.b_pos.le).neg
  have hu0 : Tendsto (fun ρ : ℝ => -((ρ^2) ^ M.b)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have hz : -(((0:ℝ)^2) ^ M.b) = 0 := by
      rw [zero_pow two_ne_zero, Real.zero_rpow M.b_pos.ne', neg_zero]
    rwa [hz] at h0
  have hu : Tendsto (fun ρ : ℝ => -((ρ^2) ^ M.b)) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu0, eventually_mem_nhdsWithin.mono fun ρ hρ =>
      show -((ρ^2) ^ M.b) ≠ 0 from
        (neg_neg_of_pos (rpow_pos_of_pos (pow_pos (show (0:ℝ) < ρ from hρ) 2) _)).ne⟩
  have hs := (Real.hasDerivAt_exp 0).tendsto_slope_zero.comp hu
  have hg := h.rpow_const (p := -peakExponent M) (Or.inl hB.ne')
  have hm := hs.mul hg
  rw [Real.exp_zero, one_mul] at hm
  refine hm.congr' (eventually_mem_nhdsWithin.mono fun ρ hρ => ?_)
  have hρ' : (0:ℝ) < ρ := hρ
  have hF : 0 < M.sublevelCDF (2 * ρ^2) := (M.sublevelCDF_mem_Ioo (by positivity)).1
  have hy : 0 < (ρ^2) ^ M.b := rpow_pos_of_pos (pow_pos hρ' 2) _
  have hFp : 0 < M.sublevelCDF (2 * ρ^2) ^ peakExponent M := rpow_pos_of_pos hF _
  have he : (d:ℝ) * peakExponent M = ((2:ℕ):ℝ) * M.b := by
    unfold peakExponent
    push_cast
    field_simp
  have hpow : (ρ^d) ^ peakExponent M = (ρ^2) ^ M.b := by
    rw [← Real.rpow_natCast ρ d, ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ'.le,
      ← Real.rpow_mul hρ'.le, he]
  have hG : (M.sublevelCDF (2 * ρ^2) / ρ^d) ^ (-peakExponent M) =
      (ρ^2) ^ M.b / M.sublevelCDF (2 * ρ^2) ^ peakExponent M := by
    rw [Real.rpow_neg (div_pos hF (pow_pos hρ' d)).le,
      Real.div_rpow hF.le (pow_pos hρ' d).le, hpow, inv_div]
  simp only [Function.comp_apply, smul_eq_mul, zero_add]
  rw [hG]
  generalize M.sublevelCDF (2 * ρ^2) ^ peakExponent M = Fp at hFp ⊢
  generalize (ρ^2) ^ M.b = y at hy ⊢
  have hy' := hy.ne'
  have hF' := hFp.ne'
  field_simp
  ring

/-- Step 7. A positive limit of the sublevel mass against the radius power
gives the likelihood deficit as a function of prior mass, with exponent
`2b/d` and coefficient `B^(-2b/d)`. -/
theorem meshPeak_of_sublevel {B : ℝ} (hB : 0 < B)
    (h : Tendsto (fun r : ℝ => M.sublevelCDF (2 * r^2) / r^d) (𝓝[>] 0) (𝓝 B)) :
    MeshPeak M (peakExponent M) (B ^ (-peakExponent M)) := by
  have hH := sublevel_deficit_ratio M hB h
  unfold MeshPeak
  rw [Metric.tendsto_nhds] at hH ⊢
  intro ε hε
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hH ε hε)
  have hη' : (0:ℝ) < η := hη
  let φ : ℝ → ℝ := fun ρ => M.sublevelCDF (2 * ρ^2)
  have hφ : Continuous φ := M.continuous_sublevelCDF.comp (by fun_prop)
  have hφ0 : φ 0 = 0 := by
    change M.sublevelCDF (2 * (0:ℝ)^2) = 0
    rw [zero_pow two_ne_zero, mul_zero, M.sublevelCDF_zero]
  have hφη : 0 < φ η := (M.sublevelCDF_mem_Ioo (by positivity)).1
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨φ η, hφη, fun z hz => ?_⟩
  obtain ⟨ρ, hρ, rfl⟩ := intermediate_value_Ioo (f := φ) hη'.le hφ.continuousOn
    (by rw [hφ0]; exact hz)
  change dist ((1 - M.likelihoodMass (M.sublevelCDF (2 * ρ^2))) /
    M.sublevelCDF (2 * ρ^2) ^ peakExponent M) (B ^ (-peakExponent M)) < ε
  rw [likelihoodMass_sublevel M ρ]
  exact hsub hρ

end ParticleReview.Shrinking
