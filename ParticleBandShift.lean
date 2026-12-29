module

public import ParticleBandBase
public import ParticleMeshHitResult
import all ParticleMeshHitPeak

/-! # Deterministic displacement of the fluid crossing

The exact remainder at the crossing equals Zδ/(1+δ). The assigned mass
exceeds this remainder by the integrated likelihood deficit. For peak
exponent below one the leading displacement is unchanged if we centre
at Zδ, and it can exceed any fixed multiple of the cutoff band.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ}

/-- Integrated leading deficit along any sequence of shrinking fluid cuts. -/
theorem band_peak_integral {p c : ℝ} (hp : 0 < p) (hc : MeshPeak M p c)
    (ht : ∀ n, 0 ≤ t n) (hr : Tendsto (fun n => r (t n)) atTop (𝓝 0)) :
    Tendsto (fun n => (r (t n) - remainderCentre M (t n)) / (r (t n))^(1+p))
      atTop (𝓝 (c / (p+1))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Metric.tendsto_nhds.mp hc _ (half_pos he))
  filter_upwards [hr.eventually_lt_const hu] with n hn
  have hN : 0 < population n := by unfold population; positivity
  have hR : 0 < r (t n) := exp_pos _
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r (t n))
    (C := ε/2 * (population n * r (t n))^p) (f := fun z =>
      (population n)^p * (1 - M.likelihoodMass z) - c * (population n * z)^p) (by
        rw [Set.uIoc_of_le hR.le]
        intro z hz
        have h : dist ((1 - M.likelihoodMass z) / z^p) c < ε/2 := hsub ⟨hz.1,hz.2.trans_lt hn⟩
        rw [Real.dist_eq] at h
        rw [Real.norm_eq_abs,show (population n)^p * (1 - M.likelihoodMass z) -
            c * (population n * z)^p = ((1 - M.likelihoodMass z) / z^p - c) *
            (population n * z)^p by
              have := hz.1
              rw [Real.mul_rpow hN.le hz.1.le]
              field_simp,
          abs_mul,abs_of_pos (rpow_pos_of_pos (mul_pos hN hz.1) p)]
        exact mul_le_mul h.le (rpow_le_rpow (mul_pos hN hz.1).le
          (mul_le_mul_of_nonneg_left hz.2 hN.le) hp.le) (by have := hz.1; positivity)
          (half_pos he).le)
  have hscale : 0 < (population n * r (t n))^p := by positivity
  have heq : (population n)^p * (1 - fluidLiveMean M (t n) M.likelihood) -
      c * (population n * r (t n))^p / (p+1) =
      ((r (t n) - remainderCentre M (t n)) / (r (t n))^(1+p) - c / (p+1)) *
        (population n * r (t n))^p := by
    change (population n)^p * (1 - remainderCentre M (t n) / r (t n)) - _ = _
    rw [Real.mul_rpow hN.le hR.le,Real.rpow_add hR,Real.rpow_one]
    field_simp
  rw [mesh_peak_integral M hp n (ht n),heq,Real.norm_eq_abs,abs_mul,sub_zero,
    abs_of_pos hR,mul_comm (ε/2 * (population n * r (t n))^p),mul_le_mul_iff_right₀ hR,
    abs_mul,abs_of_pos hscale,mul_le_mul_iff_left₀ hscale,← Real.dist_eq] at hi
  exact hi.trans_lt (half_lt_self he)

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd ht

/-- With the exact remaining integral as centre this expansion holds in every dimension. -/
theorem band_shift_corrected :
    Tendsto (fun n => (r (t n) - M.evidence * δ n / (1 + δ n)) /
      (r (t n))^(1+peakExponent M))
      atTop (𝓝 (meshPeakCoefficient M x / (peakExponent M+1))) := by
  apply (band_peak_integral M (peakExponent_pos M) (meshPeak_ellipsoid M hx)
    (fun n => (ht n).1.le) (band_rank_zero M hδ hd ht)).congr
  intro n
  rw [centre_identity M (hδ n) ((likelihood_gap_eq M _ _).mpr (ht n).2),mul_comm (δ n)]

/-- Below exponent one the rational correction to Zδ is lower order. -/
theorem band_shift (hp : peakExponent M < 1) :
    Tendsto (fun n => (r (t n) - M.evidence * δ n) / (r (t n))^(1+peakExponent M))
      atTop (𝓝 (meshPeakCoefficient M x / (peakExponent M+1))) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hv := ((stop_rpow_zero (band_rank_zero M hδ hd ht) (sub_pos.mpr hp)).mul_const
    M.evidence).div (((band_rank_ratio M hδ hd ht).pow 2).mul (hd.const_add 1)) (by positivity)
  rw [zero_mul,zero_div] at hv
  have h := (band_shift_corrected M hx hδ hd ht).sub hv
  rw [sub_zero] at h
  apply h.congr
  intro n
  have hr : 0 < r (t n) := exp_pos _
  have ha := hδ n
  have heq : (r (t n))^(1-peakExponent M) = (r (t n))^2 / (r (t n))^(1+peakExponent M) := by
    rw [← Real.rpow_two,← Real.rpow_sub hr]
    congr 1
    ring
  rw [Pi.div_apply,heq]
  field_simp
  ring

omit hx hδ hd ht in
private theorem band_scale_identity (n : ℕ) (s p y : ℝ) :
    y / (r s)^(1+p) * sqrt (population n * (r s)^(1+2*p)) = y / bandWidth n s := by
  have hN : 0 < population n := by unfold population; positivity
  have hr : 0 < r s := exp_pos _
  have hw := bandWidth_pos n s
  have he : sqrt (population n * (r s)^(1+2*p)) = (r s)^(1+p) / bandWidth n s := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
    rw [div_pow,bandWidth,Real.sq_sqrt (by positivity),← Real.rpow_two,← Real.rpow_mul hr.le,
      show (1+p)*2 = (1+2*p)+1 by ring, Real.rpow_add_one hr.ne']
    field_simp
  rw [he]
  field_simp

omit hx hδ hd ht in
private theorem band_scale_product (n : ℕ) (s p : ℝ) {a : ℝ} (ha : 0 < a) :
    population n * a^p * (r s / a)^p = population n * (r s)^p := by
  have hr : 0 < r s := exp_pos _
  rw [Real.div_rpow hr.le ha.le]
  field_simp

omit hx in
private theorem band_scale_large
    (hsep : Tendsto (fun n => population n * (δ n)^(1+2*peakExponent M)) atTop atTop) :
    Tendsto (fun n => sqrt (population n * (r (t n))^(1+2*peakExponent M))) atTop atTop := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have ha := (band_rank_ratio M hδ hd ht).rpow_const (p := 1+2*peakExponent M)
    (Or.inl hz.ne')
  exact Real.tendsto_sqrt_atTop.comp ((hsep.atTop_mul_pos (Real.rpow_pos_of_pos hz _) ha).congr
    fun n => band_scale_product n (t n) _ (hδ n))

omit hx in
private theorem band_scale_limit {ρ : ℝ}
    (hsep : Tendsto (fun n => population n * (δ n)^(1+2*peakExponent M)) atTop (𝓝 ρ)) :
    Tendsto (fun n => sqrt (population n * (r (t n))^(1+2*peakExponent M))) atTop
      (𝓝 (sqrt (ρ * M.evidence^(1+2*peakExponent M)))) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have ha := (band_rank_ratio M hδ hd ht).rpow_const (p := 1+2*peakExponent M)
    (Or.inl hz.ne')
  exact ((hsep.mul ha).congr fun n => band_scale_product n (t n) _ (hδ n)).sqrt

/-- The finite displacement from the exact integral in cutoff band widths. -/
theorem band_shift_corrected_limit {ρ : ℝ} (hsep : Tendsto
    (fun n => population n * (δ n)^(1+2*peakExponent M)) atTop (𝓝 ρ)) :
    Tendsto (fun n => (r (t n) - M.evidence * δ n / (1 + δ n)) / bandWidth n (t n)) atTop
      (𝓝 (meshPeakCoefficient M x / (peakExponent M+1) *
        sqrt (ρ * M.evidence^(1+2*peakExponent M)))) :=
  ((band_shift_corrected M hx hδ hd ht).mul (band_scale_limit M hδ hd ht hsep)).congr
    fun n => band_scale_identity n _ _ _

/-- Below exponent one the same finite displacement holds from Zδ. -/
theorem band_shift_limit (hp : peakExponent M < 1) {ρ : ℝ} (hsep : Tendsto
    (fun n => population n * (δ n)^(1+2*peakExponent M)) atTop (𝓝 ρ)) :
    Tendsto (fun n => (r (t n) - M.evidence * δ n) / bandWidth n (t n)) atTop
      (𝓝 (meshPeakCoefficient M x / (peakExponent M+1) *
        sqrt (ρ * M.evidence^(1+2*peakExponent M)))) :=
  ((band_shift M hx hδ hd ht hp).mul (band_scale_limit M hδ hd ht hsep)).congr
    fun n => band_scale_identity n _ _ _

/-- The displacement from the exact integral dominates the cutoff width on this scale. -/
theorem band_shift_corrected_large (hsep : Tendsto
    (fun n => population n * (δ n)^(1+2*peakExponent M)) atTop atTop) :
    Tendsto (fun n => (r (t n) - M.evidence * δ n / (1 + δ n)) / bandWidth n (t n))
      atTop atTop := by
  have hc := div_pos (meshPeakCoefficient_pos M x) (add_pos (peakExponent_pos M) zero_lt_one)
  exact ((band_shift_corrected M hx hδ hd ht).pos_mul_atTop hc
    (band_scale_large M hδ hd ht hsep)).congr fun n => band_scale_identity n _ _ _

/-- Centring at Zδ instead of the exact crossing can miss the entire cutoff band. -/
theorem band_shift_large (hp : peakExponent M < 1) (hsep : Tendsto
    (fun n => population n * (δ n)^(1+2*peakExponent M)) atTop atTop) :
    Tendsto (fun n => (r (t n) - M.evidence * δ n) / bandWidth n (t n)) atTop atTop := by
  have hc := div_pos (meshPeakCoefficient_pos M x) (add_pos (peakExponent_pos M) zero_lt_one)
  exact ((band_shift M hx hδ hd ht hp).pos_mul_atTop hc
    (band_scale_large M hδ hd ht hsep)).congr fun n => band_scale_identity n _ _ _

end ParticleReview.Shrinking
