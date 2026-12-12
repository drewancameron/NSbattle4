module

public import SurfaceTangentArea
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Local and integral area comparisons for regular parametrizations (G2.15) -/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory InnerProductSpace Filter Module
open scoped Topology ENNReal NNReal

namespace NestedSampling
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℝ F] in
private theorem area_comparison {f g : E → F} {s : Set E} {C : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist (g x) (g y)) (k : ℕ) :
    μHE[k] (f '' s) ≤ (C : ℝ≥0∞) ^ k * μHE[k] (g '' s) := by
  let G := f ∘ Function.invFunOn g s
  have hG (x) (hx : x ∈ s) : G (g x) = f x := by
    have ha := Function.invFunOn_pos (f := g) (s := s) (b := g x) ⟨x, hx, rfl⟩
    apply dist_le_zero.mp
    simpa [ha.2, G] using h _ ha.1 x hx
  have hl : LipschitzOnWith C G (g '' s) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hG x hx, hG y hy]
    exact h x hx y hy
  have hh := hl.hausdorffMeasure_image_le (d := (k : ℝ)) (Nat.cast_nonneg k)
  rw [ENNReal.rpow_natCast, image_image, image_congr (show EqOn (fun x => G (g x)) f s from
    fun x hx => hG x hx)] at hh
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm]
  exact mul_le_mul_right hh _

/-- At a regular point the area of every sufficiently local image lies between
the tangent area divided and multiplied by an arbitrarily small distortion factor. -/
theorem local_chart_area_bounds {f : E → F} {A : E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f A x) (hi : Function.Injective A) {C : ℝ≥0} (hC : 1 < C) :
    ∃ U ∈ 𝓝 x, ∀ s ⊆ U,
      μHE[finrank ℝ E] (f '' s) ≤ (C : ℝ≥0∞) ^ finrank ℝ E *
        (ENNReal.ofReal A.toLinearMap.normDet * volume s) ∧
      ENNReal.ofReal A.toLinearMap.normDet * volume s ≤
        (C : ℝ≥0∞) ^ finrank ℝ E * μHE[finrank ℝ E] (f '' s) := by
  obtain ⟨K, hK, hAK⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hi)
  have hK' : 0 < (K : ℝ) := hK
  have hc : 1 < (C : ℝ) := hC
  have hc' : 0 < (C : ℝ) := by linarith
  let ε := ((C : ℝ) - 1) / C
  have he : 0 < ε := div_pos (by linarith) hc'
  have he' : ε ≤ (C : ℝ) - 1 := div_le_self (by linarith) hc.le
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hf.isLittleO.bound (div_pos he hK'))
  refine ⟨u ∩ v, inter_mem hu hv, fun s hs => ?_⟩
  have hdist (y) (hy : y ∈ s) (z) (hz : z ∈ s) :
      dist (f y) (f z) ≤ C * dist (A y) (A z) ∧
      dist (A y) (A z) ≤ C * dist (f y) (f z) := by
    have h : ‖f y - f z - A (y - z)‖ ≤ ε / K * ‖y - z‖ :=
      huv (show (y,z) ∈ u ×ˢ v from ⟨(hs hy).1, (hs hz).2⟩)
    rw [map_sub, ← dist_eq_norm, ← dist_eq_norm] at h
    have ha : dist y z ≤ K * dist (A y) (A z) := hAK.le_mul_dist y z
    have hb := h.trans (mul_le_mul_of_nonneg_left ha (div_pos he hK').le)
    rw [← mul_assoc, div_mul_cancel₀ _ hK'.ne'] at hb
    have hd := (abs_le.mp ((abs_dist_sub_le (f y - f z) (A y - A z) 0).trans hb))
    simp only [dist_zero_right, ← dist_eq_norm] at hd
    constructor
    · linarith [mul_le_mul_of_nonneg_right he' (dist_nonneg (x := A y) (y := A z))]
    · have ht : (C : ℝ) * ε = C - 1 := mul_div_cancel₀ _ hc'.ne'
      linarith [mul_le_mul_of_nonneg_left hd.1 hc'.le,
        congrArg (fun a : ℝ => a * dist (A y) (A z)) ht]
  rw [← A.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume]
  exact ⟨area_comparison (g := A) (fun y hy z hz => (hdist y hy z hz).1) _,
    area_comparison (f := A) (fun y hy z hz => (hdist y hy z hz).2) _⟩


private theorem measure_le_local {X : Type*} [TopologicalSpace X] [LindelofSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] {μ ν : Measure X}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ s ⊆ U, MeasurableSet s → μ s ≤ ν s) : μ ≤ ν := by
  choose U hu hb using h
  obtain ⟨t, htc, ht⟩ := LindelofSpace.elim_nhds_subcover (fun x => interior (U x))
    (fun x => interior_mem_nhds.mpr (hu x))
  have htn : t.Nonempty := by
    by_contra! he
    simp [he] at ht
    exact Set.univ_nonempty.ne_empty ht.symm
  obtain ⟨a, rfl⟩ := htc.exists_eq_range htn
  let V := fun n => interior (U (a n))
  have hV : ⋃ n, V n = univ := by simpa [V] using ht
  apply Measure.le_iff.mpr
  intro s hs
  let W := fun n => s ∩ disjointed V n
  have hW : ⋃ n, W n = s := by unfold W; rw [← inter_iUnion, iUnion_disjointed, hV, inter_univ]
  have hdis : Pairwise (Function.onFun Disjoint W) :=
    pairwise_disjoint_mono (disjoint_disjointed V) fun n => inter_subset_right
  have hw (n) : MeasurableSet (W n) := hs.inter
    (MeasurableSet.disjointed (fun i => isOpen_interior.measurableSet) n)
  rw [← hW, measure_iUnion hdis hw, measure_iUnion hdis hw]
  exact ENNReal.tsum_le_tsum fun n => hb (a n) _ (inter_subset_right.trans
    ((disjointed_subset V n).trans interior_subset)) (hw n)

private theorem remove_area_factor {a b : ℝ≥0∞} (k : ℕ)
    (h : ∀ C : ℝ≥0, 1 < C → a ≤ (C : ℝ≥0∞) ^ k * b) : a ≤ b := by
  have ht : Tendsto (fun C : ℝ≥0 => (C : ℝ≥0∞) ^ k * b) (𝓝[>] 1) (𝓝 b) := by
    have ht : Tendsto (fun C : ℝ≥0 => (C : ℝ≥0∞) ^ k) (𝓝[>] 1) (𝓝 1) := by
      simpa only [id_eq, ENNReal.coe_pow, one_pow, ENNReal.coe_one] using
        ENNReal.tendsto_coe.mpr ((tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (fun C : ℝ≥0 => C) (𝓝[>] 1) (𝓝 1)).pow k)
    simpa using ENNReal.Tendsto.mul_const (b := b) ht (Or.inl one_ne_zero)
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono h)

/-- Normalized Hausdorff area formula for an injective parametrization with
injective strict differential and continuous rectangular Jacobian. -/
theorem chart_area_formula {f : E → F} {A : E → E →L[ℝ] F}
    (hf : ∀ x, HasStrictFDerivAt f (A x) x) (hi : Function.Injective f)
    (ha : ∀ x, Function.Injective (A x))
    (hc : Continuous fun x => (A x).toLinearMap.normDet) (s : Set E) (hs : MeasurableSet s) :
    μHE[finrank ℝ E] (f '' s) = ∫⁻ x in s, ENNReal.ofReal (A x).toLinearMap.normDet := by
  have he := (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).measurableEmbedding hi
  let J := fun x => (A x).toLinearMap.normDet
  let j := fun x => ENNReal.ofReal (J x)
  let μ := (μHE[finrank ℝ E] : Measure F).comap f
  let ν := (volume : Measure E).withDensity j
  let k := finrank ℝ E
  have hlocal (C : ℝ≥0) (hC : 1 < C) (x : E) :
      ∃ U ∈ 𝓝 x, ∀ t ⊆ U, MeasurableSet t →
        μ t ≤ (C : ℝ≥0∞) ^ (k + 1) * ν t ∧ ν t ≤ (C : ℝ≥0∞) ^ (k + 1) * μ t := by
    have hj : 0 < J x := lt_of_le_of_ne (A x).toLinearMap.normDet_nonneg
      (Ne.symm fun h => (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h)
        (LinearMap.ker_eq_bot.mpr (ha x)))
    have hjc : J x < C * J x := lt_mul_of_one_lt_left hj hC
    have h1 : ∀ᶠ y in 𝓝 x, J x < C * J y :=
      ((continuous_const.mul hc).continuousAt (x := x)).eventually (lt_mem_nhds hjc)
    have h2 : ∀ᶠ y in 𝓝 x, J y < C * J x :=
      (hc.continuousAt (x := x)).eventually (gt_mem_nhds hjc)
    obtain ⟨U, hu, hb⟩ := local_chart_area_bounds (hf x) (ha x) hC
    refine ⟨U ∩ {y | J x < C * J y ∧ J y < C * J x}, inter_mem hu (h1.and h2),
      fun t ht hmt => ?_⟩
    have hJ : Measurable j := hc.measurable.ennreal_ofReal
    have hle {a b : ℝ} (h : a < C * b) :
        ENNReal.ofReal a ≤ (C : ℝ≥0∞) * ENNReal.ofReal b := by
      simpa [ENNReal.ofReal_mul C.coe_nonneg] using ENNReal.ofReal_le_ofReal h.le
    have h3 : j x * volume t ≤ (C : ℝ≥0∞) * ν t := by
      unfold ν
      rw [withDensity_apply _ hmt, ← lintegral_const_mul _ hJ, ← setLIntegral_const]
      exact setLIntegral_mono' hmt fun y hy => hle (ht hy).2.1
    have h4 : ν t ≤ (C : ℝ≥0∞) * (j x * volume t) := by
      unfold ν
      rw [withDensity_apply _ hmt, ← mul_assoc, ← setLIntegral_const]
      exact setLIntegral_mono' hmt fun y hy => hle (ht hy).2.2
    obtain ⟨hu', hl'⟩ := hb t (ht.trans inter_subset_left)
    unfold μ
    rw [he.comap_apply]
    constructor
    · rw [pow_succ, mul_assoc]
      exact hu'.trans (mul_le_mul_right h3 _)
    · rw [pow_succ', mul_assoc]
      exact h4.trans (mul_le_mul_right hl' _)
  have hμν : μ s = ν s := by
    apply le_antisymm
    · apply remove_area_factor (k + 1)
      intro C hC
      have h : μ ≤ ((C : ℝ≥0∞) ^ (k + 1)) • ν := by
        apply measure_le_local
        intro x
        obtain ⟨U, hu, hb⟩ := hlocal C hC x
        exact ⟨U, hu, fun t ht hmt => (hb t ht hmt).1⟩
      exact h s
    · apply remove_area_factor (k + 1)
      intro C hC
      have h : ν ≤ ((C : ℝ≥0∞) ^ (k + 1)) • μ := by
        apply measure_le_local
        intro x
        obtain ⟨U, hu, hb⟩ := hlocal C hC x
        exact ⟨U, hu, fun t ht hmt => (hb t ht hmt).2⟩
      exact h s
  unfold μ ν at hμν
  rw [he.comap_apply, withDensity_apply _ hs] at hμν
  exact hμν


omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- Continuity of the rectangular Jacobian follows from the Gram determinant. -/
theorem continuous_chart_normDet {f : E → F} (hf : ContDiff ℝ 1 f) :
    Continuous (fun x => (fderiv ℝ f x).toLinearMap.normDet) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have hv (i) : Continuous (fun x => fderiv ℝ f x (b i)) :=
    (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  have hg : Continuous (fun x => Matrix.gram ℝ (fun i => fderiv ℝ f x (b i))) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.gram_apply]
    exact (hv _).inner (hv _)
  apply (hg.matrix_det.sqrt).congr
  intro x
  have h : (fderiv ℝ f x).toLinearMap.normDet ^ 2 =
      (Matrix.gram ℝ (fun i => fderiv ℝ f x (b i))).det :=
    (fderiv ℝ f x).toLinearMap.normDet_sq_eq_det_gram b
  exact (congrArg Real.sqrt h.symm).trans
    (Real.sqrt_sq (fderiv ℝ f x).toLinearMap.normDet_nonneg)


/-- The nonlinear chart change of variables of G2.15 in Euclidean parameters.
The image has multiplicity one, and its dimension may be below the ambient dimension. -/
theorem chart_area_formula_of_contDiff {f : E → F} (hf : ContDiff ℝ 1 f)
    (hi : Function.Injective f) (ha : ∀ x, Function.Injective (fderiv ℝ f x))
    (s : Set E) (hs : MeasurableSet s) :
    μHE[finrank ℝ E] (f '' s) = ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet := by
  exact chart_area_formula (fun x => hf.hasStrictFDerivAt (x := x) (by decide)) hi ha
    (continuous_chart_normDet hf) s hs

open scoped Pointwise RealInnerProductSpace

/-- The cone over a Borel subset of the tangent hyperplane at a unit vector has
volume equal to its base area divided by the ambient dimension. -/
theorem tangent_cone_volume {w : E} (hw : ‖w‖ = 1)
    {s : Set E} (hs : MeasurableSet s) (hp : ∀ y ∈ s, ⟪w, y⟫ = 1) :
    (finrank ℝ E : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • s) = μHE[finrank ℝ E - 1] s := by
  have hw' : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  let : Nontrivial E := ⟨w, 0, hw'⟩
  have hd : 0 < finrank ℝ E := finrank_pos
  let n := finrank ℝ E - 1
  let T := Ioo (0 : ℝ) 1 • s
  have ht : MeasurableSet T := by
    have h : T = (fun x => ⟪w, x⟫) ⁻¹' Ioo (0 : ℝ) 1 ∩ (fun x => ⟪w, x⟫⁻¹ • x) ⁻¹' s := by
      ext x
      unfold T; rw [Set.mem_smul]
      constructor
      · rintro ⟨r, hr, y, hy, rfl⟩
        simp only [mem_inter_iff, mem_preimage, real_inner_smul_right, hp y hy, mul_one,
          inv_smul_smul₀ hr.1.ne']
        exact ⟨hr, hy⟩
      · rintro ⟨hr, hx⟩
        exact ⟨_, hr, _, hx, smul_inv_smul₀ (show 0 < ⟪w, x⟫ from hr.1).ne' x⟩
    rw [h]
    exact (measurableSet_Ioo.preimage (by fun_prop)).inter (hs.preimage (by fun_prop))
  have hslice (r : ℝ) :
      μHE[n] (T ∩ (AffineSubspace.mk' (r • w +ᵥ (0 : E)) (ℝ ∙ w)ᗮ : Set E)) =
        (Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (t ^ n) * μHE[n] s) r := by
    have hmem (x : E) : x ∈ AffineSubspace.mk' (r • w +ᵥ (0 : E)) (ℝ ∙ w)ᗮ ↔ ⟪w,x⟫ = r := by
      rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [inner_sub_right, real_inner_smul_right, hw, sub_eq_zero]
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · have he : T ∩ (AffineSubspace.mk' (r • w +ᵥ (0 : E)) (ℝ ∙ w)ᗮ : Set E) = r • s := by
        ext x
        rw [mem_inter_iff, SetLike.mem_coe, hmem, mem_smul_set]
        constructor
        · rintro ⟨⟨a, ha, y, hy, rfl⟩, he⟩
          rw [real_inner_smul_right, hp y hy, mul_one] at he
          exact ⟨y, hy, he ▸ rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨r, hr, y, hy, rfl⟩, by rw [real_inner_smul_right, hp y hy, mul_one]⟩
      rw [he, indicator_of_mem hr, Measure.euclideanHausdorffMeasure_smul₀ _ hr.1.ne',
        ENNReal.ofReal_pow hr.1.le, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow]
      rw [show (‖r‖₊ : ℝ≥0∞) = ENNReal.ofReal r from Real.enorm_of_nonneg hr.1.le]
    · rw [indicator_of_notMem hr]
      refine Eq.trans (congrArg _ ?_) measure_empty
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨⟨a, ha, y, hy, rfl⟩, he⟩
      have h := (hmem _).mp he
      rw [real_inner_smul_right, hp y hy, mul_one] at h
      exact hr (h ▸ ha)
  have h := EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral (0 : E) hw' ht
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, ← ofReal_norm,
    hw, ENNReal.ofReal_one, one_mul] at h
  change _ * volume T = _
  rw [h, lintegral_congr_ae (ae_of_all _ hslice), lintegral_indicator measurableSet_Ioo,
    lintegral_mul_const _ (by fun_prop), ← mul_assoc]
  have hpow := Measure.volumeIoiPow_apply_Iio n ⟨1, zero_lt_one⟩
  rw [Measure.volumeIoiPow, withDensity_apply _ measurableSet_Iio,
    setLIntegral_subtype measurableSet_Ioi _ fun a : ℝ => ENNReal.ofReal (a ^ n),
    image_subtype_val_Ioi_Iio] at hpow
  rw [hpow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hn : (n : ℝ) + 1 = finrank ℝ E := by exact_mod_cast Nat.sub_add_cancel hd
  rw [hn, mul_div_cancel₀ _ (Nat.cast_pos.mpr hd).ne', one_pow, ENNReal.ofReal_one, one_mul]


omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem local_projection {w : E} (hw : ‖w‖ = 1) {C : ℝ≥0} (hc : 1 < C) :
    ∃ U ∈ 𝓝 w, LipschitzOnWith C (fun x : E => ⟪w,x⟫⁻¹ • x) U := by
  let L := innerSL ℝ w
  have h : L w = 1 := by simp [L, hw]
  have hD := ((hasStrictDerivAt_inv (h.trans_ne one_ne_zero)).comp_hasStrictFDerivAt w
    L.hasStrictFDerivAt).smul (hasStrictFDerivAt_id (𝕜 := ℝ) w)
  apply hD.exists_lipschitzOnWith_of_nnnorm_lt C
  refine lt_of_le_of_lt ?_ hc
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp [h, L, hw, ← sub_eq_add_neg]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x w, norm_smul, hw,
    Real.norm_eq_abs, mul_one, sq_abs]
  nlinarith [sq_nonneg ⟪w,x⟫]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem dist_le_radial {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : dist x y ≤ dist (a • x) (b • y) := by
  rw [dist_eq_norm, dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have h : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have he := mul_le_mul_of_nonneg_right h (sq_nonneg ‖x - y‖)
  simp only [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, hx, hy,
    Real.norm_eq_abs, mul_one, sq_abs] at he ⊢
  nlinarith [sq_nonneg (a - b)]

private theorem sphere_local_area {C : ℝ≥0} (hC : 1 < C) (w : sphere (0 : E) 1) :
    ∃ U ∈ 𝓝 w, ∀ t ⊆ U, MeasurableSet t →
      (volume : Measure E).toSphere t ≤ (C : ℝ≥0∞) ^ (finrank ℝ E - 1) * μHE[finrank ℝ E - 1] t ∧
      μHE[finrank ℝ E - 1] t ≤ (C : ℝ≥0∞) ^ finrank ℝ E * (volume : Measure E).toSphere t := by
  let d := finrank ℝ E
  let k := d - 1
  let a := fun x : E => ⟪(w : E), x⟫
  let p := fun x : E => (a x)⁻¹ • x
  have hw := norm_eq_of_mem_sphere w
  have hc : 1 < (C : ℝ) := hC
  have hc' : 0 < (C : ℝ) := by linarith
  obtain ⟨U, hu, hl⟩ := local_projection hw hC
  have ha : Continuous a := by unfold a; fun_prop
  have hn : ∀ᶠ x in 𝓝 (w : E), (C : ℝ)⁻¹ < a x :=
    ha.continuousAt.eventually (lt_mem_nhds (by simpa [a, hw] using inv_lt_one_of_one_lt₀ hc))
  refine ⟨Subtype.val ⁻¹' (U ∩ {x | (C : ℝ)⁻¹ < a x}),
    continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem hu hn), fun t ht hmt => ?_⟩
  let s := Subtype.val '' t
  have hs : MeasurableSet s :=
    (MeasurableEmbedding.subtype_coe (show MeasurableSet (sphere (0 : E) 1) from isClosed_sphere.measurableSet)).measurableSet_image.mpr hmt
  have hsu : s ⊆ U := by rintro _ ⟨x, hx, rfl⟩; exact (ht hx).1
  have hunit : ∀ x ∈ s, ‖x‖ = 1 := by rintro _ ⟨x, _, rfl⟩; exact norm_eq_of_mem_sphere x
  have hlo : ∀ x ∈ s, (C : ℝ)⁻¹ < a x := by rintro _ ⟨x, hx, rfl⟩; exact (ht hx).2
  have hpos (x) (hx : x ∈ s) : 0 < a x := (inv_pos.mpr hc').trans (hlo x hx)
  have hhi (x) (hx : x ∈ s) : a x ≤ 1 := by
    simpa [a, hw, hunit x hx] using real_inner_le_norm (w : E) x
  have hle (x) (hx : x ∈ s) : 1 ≤ (a x)⁻¹ := one_le_inv₀ (hpos x hx) |>.mpr (hhi x hx)
  have hdist (x) (hx : x ∈ s) (y) (hy : y ∈ s) : dist x y ≤ dist (p x) (p y) :=
    dist_le_radial (hunit x hx) (hunit y hy) (hle x hx) (hle y hy)
  have hi : InjOn p s := by
    intro x hx y hy hxy
    exact dist_le_zero.mp (by simpa only [hxy, dist_self] using hdist x hx y hy)
  have hps : MeasurableSet (p '' s) :=
    hs.image_of_continuousOn_injOn (hl.mono hsu).continuousOn hi
  have hplane : ∀ y ∈ p '' s, ⟪(w : E),y⟫ = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    unfold p
    rw [real_inner_smul_right]
    exact inv_mul_cancel₀ (hpos x hx).ne'
  have hcone := tangent_cone_volume hw hps hplane
  have hupper : μHE[k] (p '' s) ≤ (C : ℝ≥0∞) ^ k * μHE[k] s := by
    simpa only [image_id] using area_comparison (f := p) (g := id) (s := s)
      (lipschitzOnWith_iff_dist_le_mul.mp (hl.mono hsu)) k
  have hlower : μHE[k] s ≤ μHE[k] (p '' s) := by
    simpa using area_comparison (C := 1) (f := id) (g := p) (s := s)
      (fun x hx y hy => by simpa using hdist x hx y hy) k
  rw [Measure.toSphere_apply' _ hmt, ← isometry_subtype_coe.euclideanHausdorffMeasure_image]
  constructor
  · refine le_trans ?_ hupper
    rw [← hcone]
    apply mul_le_mul_right
    apply measure_mono
    rintro _ ⟨r, hr, x, hx, rfl⟩
    have hz := hpos x hx
    refine ⟨r * a x, ⟨mul_pos hr.1 hz, (mul_le_of_le_one_right hr.1.le
      (hhi x hx)).trans_lt hr.2⟩, p x, ⟨x, hx, rfl⟩, ?_⟩
    simp [p, smul_smul, hz.ne']
  · refine hlower.trans ?_
    rw [← hcone, mul_left_comm]
    apply mul_le_mul_right
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow hc'.le,
      ← Measure.addHaar_smul_of_nonneg _ hc'.le]
    apply measure_mono
    rintro _ ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    have hb := (inv_lt_comm₀ hc' (hpos x hx)).mp (hlo x hx)
    refine ⟨(r * (a x)⁻¹ / C) • x, ⟨_, ⟨div_pos (mul_pos hr.1 (inv_pos.mpr (hpos x hx))) hc',
      (div_lt_one hc').mpr ((mul_lt_of_lt_one_left (inv_pos.mpr (hpos x hx)) hr.2).trans hb)⟩,
      x, hx, rfl⟩, ?_⟩
    simp only [p, smul_smul, mul_div_cancel₀ _ hc'.ne']

/-- The polar measure used for the angular disintegration is exactly normalized
Hausdorff area on the unit sphere, with no extra dimensional constant. -/
theorem volume_toSphere_eq_area (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (volume : Measure E).toSphere = μHE[finrank ℝ E - 1] := by
  cases isEmpty_or_nonempty (sphere (0 : E) 1)
  · exact Subsingleton.elim _ _
  let μ := (volume : Measure E).toSphere
  let ν : Measure (sphere (0 : E) 1) := μHE[finrank ℝ E - 1]
  ext t
  apply le_antisymm
  · apply remove_area_factor (finrank ℝ E - 1)
    intro C hC
    have h : μ ≤ ((C : ℝ≥0∞) ^ (finrank ℝ E - 1)) • ν := by
      apply measure_le_local
      intro x
      obtain ⟨U, hu, hb⟩ := sphere_local_area hC x
      exact ⟨U, hu, fun s hs hms => (hb s hs hms).1⟩
    exact h t
  · apply remove_area_factor (finrank ℝ E)
    intro C hC
    have h : ν ≤ ((C : ℝ≥0∞) ^ finrank ℝ E) • μ := by
      apply measure_le_local
      intro x
      obtain ⟨U, hu, hb⟩ := sphere_local_area hC x
      exact ⟨U, hu, fun s hs hms => (hb s hs hms).2⟩
    exact h t
end NestedSampling
