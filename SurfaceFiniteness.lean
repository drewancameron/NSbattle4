module

public import SurfaceJacobian
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-! # Finiteness of physical surface measure on interior mass shells -/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory InnerProductSpace Filter Module
open scoped Topology RealInnerProductSpace ENNReal NNReal

namespace NestedSampling.Model
variable {d : ℕ}

private theorem measure_image_le {E F : Type*} [MetricSpace E] [MetricSpace F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {s : Set E} {C : ℝ≥0} (h : LipschitzOnWith C f s) (k : ℕ) :
    Measure.euclideanHausdorffMeasure k (f '' s) ≤
      (C : ℝ≥0∞) ^ k * Measure.euclideanHausdorffMeasure k s := by
  have hh := h.hausdorffMeasure_image_le (d := (k : ℝ)) (Nat.cast_nonneg k)
  rw [ENNReal.rpow_natCast] at hh
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm]
  exact mul_le_mul_right hh _

/-- Near a regular shell point the energy surface lies in a Lipschitz graph over a
bounded subset of the hyperplane perpendicular to its ray. -/
private theorem exists_finite_area_nhds (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) (w : sphere (0 : Point d) 1) :
    ∃ U ∈ 𝓝 (M.shellPoint m v w),
      Measure.euclideanHausdorffMeasure (d - 1) (U ∩ {p | M.V p = v}) < ∞ := by
  let x := M.shellPoint m v w
  let K := (ℝ ∙ (w : Point d))ᗮ
  let F := fun u : K × ℝ => M.V (x + (u.1 : Point d) + u.2 • (w : Point d))
  let u : K × ℝ := (0, 0)
  have hsub : ContDiff ℝ 3 (fun u : K × ℝ => (u.1 : Point d)) := K.subtypeL.contDiff.comp contDiff_fst
  have hF : ContDiff ℝ 3 F := M.V_smooth.comp ((contDiff_const.add hsub).add (contDiff_snd.smul contDiff_const))
  have hD := hF.hasStrictFDerivAt (x := u) (by decide)
  have hi : (fderiv ℝ F u ∘L .inr ℝ K ℝ).IsInvertible := by
    have hb := (M.energySlope_pos hm w hv).ne'
    let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hb)
    refine ⟨e, ?_⟩
    have hr : HasDerivAt (fun r : ℝ => F (0, r)) (M.energySlope m w v) 0 := by
      have h := M.hasDerivAt_rayPotential x (w : Point d) 0
      unfold rayPotential at h
      simpa [F, x, energySlope, shellPoint] using h
    exact (hr.hasFDerivAt_equiv hb).unique
      (hD.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right (0 : K) 0))
  let φ := hD.implicitFunctionOfProdDomain hi
  let G := fun y : K => x + (y : Point d) + φ y • (w : Point d)
  have hG := ((K.subtypeL.hasStrictFDerivAt (x := (0 : K))).const_add x).add
    ((hD.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).smul_const (w : Point d))
  obtain ⟨C, s, hs, hL⟩ : ∃ C, ∃ s ∈ 𝓝 (0 : K), LipschitzOnWith C G s := hG.exists_lipschitzOnWith
  let D := s ∩ ball (0 : K) 1
  have hD₀ : D ∈ 𝓝 (0 : K) := inter_mem hs (ball_mem_nhds _ zero_lt_one)
  have hw := norm_eq_of_mem_sphere w
  have hw' : (w : Point d) ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have hk := (ℝ ∙ (w : Point d)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hw', finrank_euclideanSpace_fin] at hk
  have hdim : finrank ℝ K = d - 1 := by dsimp [K]; omega
  have hfin : Measure.euclideanHausdorffMeasure (d - 1) (G '' D) < ∞ := by
    apply (measure_image_le (hL.mono inter_subset_left) _).trans_lt
    rw [← hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact ENNReal.mul_lt_top (by finiteness) ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top)
  let t := fun p : Point d => ⟪(w : Point d), p - x⟫
  let y := fun p : Point d => (⟨p - x - t p • (w : Point d), by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp [t, inner_sub_right, real_inner_smul_right, hw]⟩ : K)
  have ht : Continuous t := by dsimp [t]; fun_prop
  have hy : Continuous y := by
    apply Continuous.subtype_mk
    exact (continuous_id.sub continuous_const).sub (ht.smul continuous_const)
  have hcoord : Tendsto (fun p => (y p, t p)) (𝓝 x) (𝓝 u) := by
    have h0 : y x = 0 := Subtype.ext (by simp [y, t])
    simpa [u, h0, show t x = 0 by simp [t]] using ((hy.prodMk ht).continuousAt (x := x)).tendsto
  have hy₀ : Tendsto y (𝓝 x) (𝓝 0) := continuous_fst.continuousAt.tendsto.comp hcoord
  have hshell (p : Point d) : x + (y p : Point d) + t p • (w : Point d) = p := by
    change x + (p - x - _ ) + _ = p
    abel
  have hlocal : ∀ᶠ p in 𝓝 x, M.V p = v → p ∈ G '' D := by
    filter_upwards [hy₀.eventually hD₀, hcoord.eventually (hD.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi)] with p hp hφ hV
    have he : F (y p, t p) = F u := by
      simpa [F, u, hshell, x, M.potential_shellPoint hm hv.le w] using hV
    exact ⟨y p, hp, by change x + (y p : Point d) + φ (y p) • _ = p; rw [show φ (y p) = t p from hφ.mp he, hshell]⟩
  exact ⟨_, hlocal, (measure_mono (fun p hp => hp.1 hp.2)).trans_lt hfin⟩

private theorem shell_isCompact (M : Model d) {m : Point d} (hm : M.V m = 0)
    (a : Ioo (0 : ℝ) 1) : IsCompact {p | M.mass p = a} := by
  rw [← M.range_massShellPoint hm a]
  exact isCompact_range <| (M.continuous_massShellPoint hm).comp
    (f := fun w : sphere (0 : Point d) 1 => (a, w)) (continuous_const.prodMk continuous_id)

private theorem energy_of_mem_shell (M : Model d) {m : Point d} (hm : M.V m = 0)
    (a : Ioo (0 : ℝ) 1) {p : Point d} (hp : M.mass p = a) :
    M.V p = M.energyMassIso.symm a := by
  obtain ⟨w, rfl⟩ := (M.range_massShellPoint hm a).symm.subset hp
  exact M.potential_shellPoint hm (M.energyMassIso.symm a).2.le w

/-- Every interior mass shell has finite physical Hausdorff area. -/
theorem euclideanHausdorffMeasure_massShell_lt_top (M : Model d) (a : Ioo (0 : ℝ) 1) :
    Measure.euclideanHausdorffMeasure (d - 1) {p | M.mass p = a} < ∞ := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  apply (shell_isCompact M hm a).measure_lt_top_of_nhdsWithin
  intro x hx
  obtain ⟨w, rfl⟩ := (M.range_massShellPoint hm a).symm.subset hx
  obtain ⟨U, hU, hμ⟩ := exists_finite_area_nhds M hm (M.energyMassIso.symm a).2 w
  exact ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin,
    (measure_mono (inter_subset_inter_right U (fun p hp => energy_of_mem_shell M hm a hp))).trans_lt hμ⟩

/-- On every interior shell, the physical surface weight is integrable against
every bounded Borel test. -/
theorem integrableOn_massShell (M : Model d) (a : Ioo (0 : ℝ) 1)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    IntegrableOn (fun x => f x * (M.p x / ‖gradient M.mass x‖)) {p | M.mass p = a}
      (Measure.euclideanHausdorffMeasure (d - 1)) := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  let v : ℝ := M.energyMassIso.symm a
  have hv : 0 < v := (M.energyMassIso.symm a).2
  let S := {p | M.mass p = a}
  have hV (p) (hp : p ∈ S) : M.V p = v := energy_of_mem_shell M hm a hp
  have hgrad : Continuous (gradient M.V) :=
    (toDual ℝ (Point d)).symm.continuous.comp (M.V_smooth.fderiv_right (m := 1) (by decide)).continuous
  have hnormal : ContinuousOn (fun p => ‖gradient M.mass p‖) S := by
    apply ((continuous_const (y := deriv M.sublevelCDF v)).smul hgrad).norm.continuousOn.congr
    intro p hp
    change ‖gradient M.mass p‖ = ‖deriv M.sublevelCDF v • gradient M.V p‖
    rw [M.gradient_mass_eq_smul ((hV p hp).trans_gt hv), hV p hp]
  have hweight := M.p_smooth.continuous.continuousOn.div hnormal
    (fun x hx => norm_ne_zero_iff.mpr ((massRegular_of_model M).gradient_ne_zero x
      ((show M.mass x = (a : ℝ) from hx).symm ▸ a.2)))
  have hK := shell_isCompact M hm a
  exact (hweight.integrableOn_of_subset_isCompact hK hK.measurableSet Subset.rfl
    (M.euclideanHausdorffMeasure_massShell_lt_top a).ne).bdd_mul hf.aestronglyMeasurable (ae_of_all _ hC)

/-- Every interior mass shell has positive physical Hausdorff area. Its orthogonal
projection onto a hyperplane through the minimum contains a neighborhood of the minimum. -/
theorem euclideanHausdorffMeasure_massShell_pos (M : Model d) (a : Ioo (0 : ℝ) 1) :
    0 < Measure.euclideanHausdorffMeasure (d - 1) {p | M.mass p = a} := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  have : Nonempty (Fin d) := ⟨⟨0, lt_of_lt_of_le (by decide : 0 < 2) M.dim⟩⟩
  obtain ⟨w₀, hw₀⟩ := NormedSpace.sphere_nonempty (x := (0 : Point d)).mpr zero_le_one
  let w : sphere (0 : Point d) 1 := ⟨w₀, hw₀⟩
  let K := (ℝ ∙ (w : Point d))ᗮ
  let Q := fun p : Point d => K.orthogonalProjectionOnto (p - m)
  let S := {p | M.mass p = a}
  let v : ℝ := M.energyMassIso.symm a
  have hv : 0 < v := (M.energyMassIso.symm a).2
  let R := M.energyRadius m w (v + 1)
  let line := fun (y : K) (r : ℝ) => m + (y : Point d) + r • (w : Point d)
  have hcont (r : ℝ) : Continuous (fun y : K => M.V (line y r)) :=
    M.V_smooth.continuous.comp ((continuous_const.add K.subtypeL.continuous).add continuous_const)
  have hlow : M.V (line 0 0) < v := by simpa [line, hm] using hv
  have hhigh : v < M.V (line 0 R) := by
    have he := M.potential_shellPoint hm (v := v + 1) (by linarith) w
    simpa [line, shellPoint, R] using (show v < v + 1 by linarith).trans_eq he.symm
  have hproj : K.orthogonalProjectionOnto (w : Point d) = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      ((ℝ ∙ (w : Point d)).le_orthogonal_orthogonal (Submodule.mem_span_singleton_self _))
  have hU : Q '' S ∈ 𝓝 (0 : K) := by
    filter_upwards [(isOpen_lt (hcont 0) continuous_const).mem_nhds hlow,
      (isOpen_lt continuous_const (hcont R)).mem_nhds hhigh] with y hlo hhi
    have hc : Continuous (fun r => M.V (line y r)) :=
      M.V_smooth.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨r, hr⟩ := intermediate_value_univ 0 R hc ⟨hlo.le, hhi.le⟩
    refine ⟨line y r, ?_, ?_⟩
    · change M.sublevelCDF (M.V (line y r)) = a
      change M.V (line y r) = v at hr
      rw [hr]
      change M.sublevelCDF (M.energyMassIso.symm a) = a
      rw [← M.energyMassIso_apply (M.energyMassIso.symm a), M.energyMassIso.apply_symm_apply]
    · change K.orthogonalProjectionOnto (m + (y : Point d) + r • (w : Point d) - m) = y
      rw [show m + (y : Point d) + r • (w : Point d) - m = (y : Point d) + r • (w : Point d) by abel]
      simp [hproj, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hQ : LipschitzWith 1 Q := LipschitzWith.of_dist_le_mul fun p q => by
    simpa [Q] using K.lipschitzWith_orthogonalProjectionOnto.dist_le_mul (p - m) (q - m)
  have hw : (w : Point d) ≠ 0 := norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere w).trans_ne one_ne_zero)
  have hk := (ℝ ∙ (w : Point d)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hw, finrank_euclideanSpace_fin] at hk
  have hdim : finrank ℝ K = d - 1 := by dsimp [K]; omega
  have hle := measure_image_le (s := S) hQ.lipschitzOnWith (d - 1)
  rw [← hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at hle
  exact (Measure.measure_pos_of_mem_nhds volume hU).trans_le (by simpa [hdim] using hle)

/-- The total physical coarea weight on each interior mass shell is strictly positive. -/
theorem tau_one_pos (M : Model d) (a : Ioo (0 : ℝ) 1) : 0 < tau M a (fun _ => 1) := by
  let S := {p | M.mass p = a}
  have hi := M.integrableOn_massShell a (f := fun _ => 1) measurable_const (C := 1) (by simp)
  simp only [one_mul] at hi
  have hw (p) (hp : p ∈ S) : 0 < M.p p / ‖gradient M.mass p‖ := div_pos (M.p_pos _) <|
    norm_pos_iff.mpr ((massRegular_of_model M).gradient_ne_zero p
      ((show M.mass p = (a : ℝ) from hp).symm ▸ a.2))
  simp only [tau, one_mul]
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x =>
    div_nonneg (M.p_pos x).le (norm_nonneg _)) hi).mpr
  exact (M.euclideanHausdorffMeasure_massShell_pos a).trans_le
    (measure_mono (fun p hp => ⟨(hw p hp).ne', hp⟩))

end NestedSampling.Model
