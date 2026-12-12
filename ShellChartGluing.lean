module

public import ShellChartTransfer
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # Stereographic charts for the nonlinear surface formula (G2.15–21) -/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory InnerProductSpace Filter Module
open scoped Topology RealInnerProductSpace

namespace NestedSampling.Model
variable {d : ℕ}

private theorem stereo_immersion (w : sphere (0 : Point d) 1)
    (x : (ℝ ∙ (w : Point d))ᗮ) :
    Function.Injective (fderiv ℝ (fun y => (stereoInvFun (norm_eq_of_mem_sphere w) y : Point d)) x) := by
  let A := (ℝ ∙ (w : Point d))ᗮ
  let c := fun y : A => (stereoInvFun (norm_eq_of_mem_sphere w) y : Point d)
  let g := stereoToFun (w : Point d)
  have hc : ContDiff ℝ 1 c := contDiff_stereoInvFunAux.comp A.subtypeL.contDiff
  have hn : innerSL ℝ (w : Point d) (c x) ≠ 1 := by
    intro h
    have he := (inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere w)
      (norm_eq_of_mem_sphere (stereoInvFun (norm_eq_of_mem_sphere w) x))).mp h
    exact stereoInvFun_ne_north_pole (norm_eq_of_mem_sphere w) x (Subtype.ext he.symm)
  have hg : DifferentiableAt ℝ g (c x) := by
    apply (contDiffOn_stereoToFun (n := 1)).differentiableOn (by decide) _ hn |>.differentiableAt
    exact ((innerSL ℝ (w : Point d)).continuous.continuousAt.eventually_ne hn)
  have hgc : g ∘ c = id := funext (stereo_right_inv (norm_eq_of_mem_sphere w))
  have h := fderiv_comp x hg (hc.differentiable (by decide) x)
  rw [hgc, fderiv_id] at h
  have hinv : Function.LeftInverse (fderiv ℝ g (c x)) (fderiv ℝ c x) :=
    fun y => DFunLike.congr_fun h.symm y
  exact hinv.injective

/-- Two stereographic charts suffice, with disjoint Borel pieces even when the
test set contains a pole. -/
private theorem shellPoint_image_of_stereo (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v)
    (hchart : ∀ w : sphere (0 : Point d) 1,
      let c := stereoInvFun (norm_eq_of_mem_sphere w)
      ∀ t : Set (ℝ ∙ (w : Point d))ᗮ, MeasurableSet t →
        Measure.euclideanHausdorffMeasure (d - 1) (M.shellPoint m v '' (c '' t)) =
          ∫⁻ u in c '' t, ENNReal.ofReal (M.radialSurfaceFactor m v u)
            ∂(volume : Measure (Point d)).toSphere)
    (s : Set (sphere (0 : Point d) 1)) (hs : MeasurableSet s) :
    Measure.euclideanHausdorffMeasure (d - 1) (M.shellPoint m v '' s) =
      ∫⁻ u in s, ENNReal.ofReal (M.radialSurfaceFactor m v u)
        ∂(volume : Measure (Point d)).toSphere := by
  let μ := (Measure.euclideanHausdorffMeasure (d - 1)).comap (M.shellPoint m v)
  let ν := (volume : Measure (Point d)).toSphere.withDensity
    (fun u => ENNReal.ofReal (M.radialSurfaceFactor m v u))
  have he := (M.isClosedEmbedding_shellPoint hm hv).measurableEmbedding
  have hu (w : sphere (0 : Point d) 1) (t : Set (sphere (0 : Point d) 1))
      (ht : MeasurableSet t) (hw : w ∉ t) : μ t = ν t := by
    let c := stereoInvFun (norm_eq_of_mem_sphere w)
    have him : c '' (c ⁻¹' t) = t := by
      apply image_preimage_eq_of_subset
      intro x hx
      exact ⟨stereoToFun (w : Point d) x, stereo_left_inv (norm_eq_of_mem_sphere w)
        (fun h => hw (Subtype.ext h ▸ hx))⟩
    have h := hchart w (c ⁻¹' t) ((continuous_stereoInvFun _).measurable ht)
    unfold μ ν
    rw [he.comap_apply, withDensity_apply _ ht]
    unfold c at him
    rw [him] at h
    exact h
  suffices h : μ s = ν s by
    unfold μ ν at h
    rw [he.comap_apply, withDensity_apply _ hs] at h
    exact h
  rcases s.eq_empty_or_nonempty with h | ⟨w, _⟩
  · simp [h]
  let z : sphere (0 : Point d) 1 := ⟨-(w : Point d), by simp [norm_eq_of_mem_sphere]⟩
  have hzw : z ≠ w := by
    intro h
    have hn : -(w : Point d) = w := congrArg Subtype.val h
    have heq := congrArg (fun x => ⟪x, (w : Point d)⟫) hn
    simp [inner_neg_left, norm_eq_of_mem_sphere] at heq
    linarith
  have hms := measurableSet_singleton w
  rw [← measure_inter_add_sdiff s hms, ← measure_inter_add_sdiff (μ := ν) s hms,
    hu z (s ∩ {w}) (hs.inter hms) (fun h => hzw h.2),
    hu w (s \ {w}) (hs.diff hms) (fun h => h.2 rfl)]


/-- G2.15–16, on every Borel set of directions at each positive energy. -/
theorem shellPoint_image_area (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v)
    (s : Set (sphere (0 : Point d) 1)) (hs : MeasurableSet s) :
    Measure.euclideanHausdorffMeasure (d - 1) (M.shellPoint m v '' s) =
      ∫⁻ u in s, ENNReal.ofReal (M.radialSurfaceFactor m v u)
        ∂(volume : Measure (Point d)).toSphere := by
  apply M.shellPoint_image_of_stereo hm hv _ s hs
  intro w
  let K := (ℝ ∙ (w : Point d))ᗮ
  let c := stereoInvFun (norm_eq_of_mem_sphere w)
  have hw : (w : Point d) ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere w).trans_ne one_ne_zero)
  have hd : finrank ℝ K = d - 1 := by
    have h := (ℝ ∙ (w : Point d)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hw, finrank_euclideanSpace_fin] at h
    unfold K
    omega
  have hc : ContDiff ℝ 1 (fun y => (c y : Point d)) :=
    contDiff_stereoInvFunAux.comp K.subtypeL.contDiff
  have hi : Function.Injective c := (isOpenEmbedding_stereographic_symm
    (norm_eq_of_mem_sphere w)).injective
  exact M.shellPoint_image_chart_area hm hv hd c hc hi (stereo_immersion w)

/-- G2.21 at every interior mass, with the physical Euclidean surface measure. -/
theorem tau_eq_massAngularTrace (M : Model d) {m : Point d} (hm : M.V m = 0)
    (a : Ioo (0 : ℝ) 1) (f : Point d → ℝ) :
    tau M a f = M.massAngularTrace m a f :=
  M.tau_eq_massAngularTrace_of_chart_area hm a
    (M.shellPoint_image_area hm (M.energyMassIso.symm a).2) f

end NestedSampling.Model
