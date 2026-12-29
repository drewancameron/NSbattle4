module

public import ParticleBandLayerMoments
public import ParticleBandJoint
public import Mathlib.Probability.Moments.Covariance

/-! # Mixed second moments of the live layers

Both offsets use the same stopped cloud. Polarization uses their joint
weak law and the cubic tails of the two marginals.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

section
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {X Y : ∀ n, Ω n → ℝ}
  {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q] {f g : A → ℝ}

omit [IsProbabilityMeasure Q] in
private theorem band_polarize (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) :
    ((∫ z, f z ^ 2 ∂Q) + (∫ z, g z ^ 2 ∂Q) - ∫ z, (f z - g z) ^ 2 ∂Q) / 2 =
      ∫ z, f z * g z ∂Q := by
  erw [← integral_add hf.integrable_sq hg.integrable_sq,
    ← integral_sub (hf.integrable_sq.add hg.integrable_sq) (hf.sub hg).integrable_sq,
    ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [Pi.add_apply,Pi.sub_apply]; ring)

/-- A mixed second moment from the two variables and their difference. -/
theorem TimeMoments.product (hx : TimeMoments P X Q f) (hy : TimeMoments P Y Q g)
    (hd : TimeMoments P (fun n ω => X n ω - Y n ω) Q (fun z => f z - g z)) :
    Tendsto (fun n => ∫ ω, X n ω * Y n ω ∂P n) atTop (𝓝 (∫ z, f z * g z ∂Q)) := by
  have h := ((hx.2.2.2.1.add hy.2.2.2.1).sub hd.2.2.2.1).div_const 2
  rw [band_polarize hx.2.1 hy.2.1] at h
  refine h.congr' ?_
  filter_upwards [hx.1,hy.1] with n hn hm
  exact band_polarize hn hm

end

variable {x : Point d} (hx : M.V x = 0)
variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd hbig ht

/-- The difference of the two scaled layers includes labels at the
lower endpoint and excludes those at the upper endpoint when D ≤ E. -/
theorem gaussian_band_layer_sub_moments (D E : ℝ) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => bandLayer M δ t n ω D - bandLayer M δ t n ω E)
      (gaussianReal 0 (rareCoefficient M x).toNNReal)
      (fun z => max 0 (z - D) - max 0 (z - E)) := by
  have hw := gaussian_band_joint_layers M hx hδ hd hbig ht
    (a := fun _ : Fin 0 => t) (fun i => i.elim0) ![D,E]
  have hc : Continuous (fun p : ℝ × (Fin 0 → ℝ) × (Fin 2 → ℝ) => p.2.2 0 - p.2.2 1) := by
    fun_prop
  have h : CubicTail (runLaw M.toSamplerData)
      (fun n ω => |bandLayer M δ t n ω D - bandLayer M δ t n ω E|) :=
    ((band_layer_tail M hδ hd hbig ht D).add (band_layer_tail M hδ hd hbig ht E)).mono
      (Eventually.of_forall fun _ _ => abs_sub ..)
  obtain ⟨_,_,hh⟩ := h
  exact time_moments_of_tail (hw.continuous_comp hc) hh

/-- The product limit uses one Gaussian draw for both layers. -/
theorem gaussian_band_layer_product (D E : ℝ) :
    Tendsto (fun n => ∫ ω, bandLayer M δ t n ω D * bandLayer M δ t n ω E
      ∂runLaw M.toSamplerData n) atTop (𝓝 (∫ z, max 0 (z - D) * max 0 (z - E)
        ∂gaussianReal 0 (rareCoefficient M x).toNNReal)) :=
  (gaussian_band_layer_moments M hx hδ hd hbig ht D).product
    (gaussian_band_layer_moments M hx hδ hd hbig ht E)
    (gaussian_band_layer_sub_moments M hx hδ hd hbig ht D E)

/-- Actual covariance of two layers at the same first strict hit. -/
theorem gaussian_band_layer_covariance (D E : ℝ) :
    Tendsto (fun n => covariance (fun ω => bandLayer M δ t n ω D)
      (fun ω => bandLayer M δ t n ω E) (runLaw M.toSamplerData n)) atTop
        (𝓝 (covariance (fun z => max 0 (z - D)) (fun z => max 0 (z - E))
          (gaussianReal 0 (rareCoefficient M x).toNNReal))) := by
  have hu := gaussian_band_layer_moments M hx hδ hd hbig ht D
  have hv := gaussian_band_layer_moments M hx hδ hd hbig ht E
  rw [covariance_eq_sub hu.2.1 hv.2.1]
  refine ((gaussian_band_layer_product M hx hδ hd hbig ht D E).sub
    (hu.2.2.1.mul hv.2.2.1)).congr' ?_
  filter_upwards [hu.1,hv.1] with n hn hm
  exact (covariance_eq_sub hn hm).symm

end ParticleReview.Shrinking
