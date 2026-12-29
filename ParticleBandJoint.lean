module

public import ParticleBandProfile
public import ParticleBandVector
import CutoffFluctuationMoment
import StoppingMeasurability
import StoppingPath

/-! # Joint Gaussian band law at the first strict hit

All strict deficits, the physical cutoff and the scaled live layers
are driven by one draw. The levels for the deficits may be arbitrary
deterministic sequences asymptotic to the exact crossing rank. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ}

theorem bandMax_measurable (δ t : ℕ → ℝ) (n : ℕ) : Measurable (bandMax M δ t n) := by
  have hm := measurable_from_prod_countable_left
    (f := fun z : Noise M.toSamplerData n × ℕ => currentMass M n z.1 z.2)
    (measurable_currentMass M n)
  exact ((hm.comp (measurable_id.prodMk (measurable_stopIndex M.toSamplerData n (δ n)))).sub_const
    _).div_const _

theorem bandDeficit_measurable (δ t : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    Measurable (fun ω => bandDeficit M δ t n ω a) := by
  have hm := measurable_from_prod_countable_left
    (f := fun z : Noise M.toSamplerData n × ℕ => gridTotal (.gaussian M) (rankMark M a) n z.1 z.2)
    (measurable_gridTotal (.gaussian M) (rankMark_measurable M a) n)
  exact ((hm.comp (measurable_id.prodMk (measurable_stopIndex M.toSamplerData n (δ n)))).const_sub
    a).div_const _

theorem bandLayer_measurable (δ t : ℕ → ℝ) (n : ℕ) (D : ℝ) :
    Measurable (fun ω => bandLayer M δ t n ω D) := by
  let a := r (t n) + D * bandWidth n (t n)
  have hm := measurable_from_prod_countable_left
    (f := fun z : Noise M.toSamplerData n × ℕ => liveMean M.toSamplerData n z.1 z.2 (rankMark M a))
    (fun i => measurable_liveMean M.toSamplerData n i (rankMark_measurable M a))
  exact ((hm.comp (measurable_id.prodMk (measurable_stopIndex M.toSamplerData n (δ n)))).const_sub
    1).const_mul _

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {m k : ℕ} {a : Fin m → ℕ → ℝ}

include hx hδ hd hbig ht

/-- Joint convergence to the diagonal for every finite family of deterministic
levels asymptotic to the crossing rank. The first coordinate is the maximum. -/
theorem gaussian_band_joint (ha : ∀ i, Tendsto (fun n => a i n / r (t n)) atTop (𝓝 1)) :
    TendstoInDistribution (fun n ω =>
      (bandMax M δ t n ω, fun i => bandDeficit M δ t n ω (a i n))) atTop
      (fun z => (z, fun _ : Fin m => z)) (runLaw M.toSamplerData)
      (gaussianReal 0 (rareCoefficient M x).toNNReal) :=
  band_vector_transfer (f := fun _ z => z) (bandMax_measurable M δ t)
    (gaussian_band_cutoff M hx hδ hd hbig ht) (fun n i => bandDeficit_measurable M δ t n (a i n))
    (fun _ => continuous_id) (fun i => gaussian_band_deficit_close M hx hδ hd hbig ht (ha i))

/-- Any finite list of fixed real offsets uses the same Gaussian draw. -/
theorem gaussian_band_offsets (D : Fin m → ℝ) :
    TendstoInDistribution (fun n ω => (bandMax M δ t n ω, fun i => bandAt M δ t n ω (D i)))
      atTop (fun z => (z, fun _ : Fin m => z)) (runLaw M.toSamplerData)
      (gaussianReal 0 (rareCoefficient M x).toNNReal) :=
  gaussian_band_joint M hx hδ hd hbig ht
    (a := fun i n => r (t n) + D i * bandWidth n (t n))
    (fun i => band_offset_ratio M hδ hd hbig ht (D i))

/-- The cutoff, the deficits and the live layers converge jointly.
The two lists of levels may differ and either list may be empty. -/
theorem gaussian_band_joint_layers (ha : ∀ i, Tendsto (fun n => a i n / r (t n)) atTop (𝓝 1))
    (D : Fin k → ℝ) :
    TendstoInDistribution (fun n ω =>
      (bandMax M δ t n ω, (fun i => bandDeficit M δ t n ω (a i n)),
        fun j => bandLayer M δ t n ω (D j))) atTop
      (fun z => (z, (fun _ : Fin m => z), fun j => max 0 (z - D j))) (runLaw M.toSamplerData)
      (gaussianReal 0 (rareCoefficient M x).toNNReal) := by
  have hc : Continuous (fun p : ℝ × (Fin m → ℝ) =>
      (p.1,p.2,fun j => max 0 (p.1 - D j))) := by fun_prop
  have h := (gaussian_band_joint M hx hδ hd hbig ht ha).continuous_comp hc
  refine band_sub_transfer h (fun n => Measurable.aemeasurable ?_) ?_
  · exact (bandMax_measurable M δ t n).prodMk
      ((measurable_pi_iff.mpr fun i => bandDeficit_measurable M δ t n (a i n)).prodMk
        (measurable_pi_iff.mpr fun j => bandLayer_measurable M δ t n (D j)))
  intro ε he
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
    (gaussian_band_layers_uniform M hx hδ hd hbig ht ‖D‖ ε he)
  intro ω hω
  by_contra! hbad
  have hv (j : Fin k) : |bandLayer M δ t n ω (D j) - max 0 (bandMax M δ t n ω - D j)| < ε := by
    have hD : |D j| ≤ ‖D‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm D j
    exact lt_of_not_ge fun hg => hbad ⟨D j,abs_le.mp hD,hg⟩
  simp only [mem_ofPred_eq,Function.comp_apply,Prod.mk_sub_mk,Prod.norm_mk,sub_self,norm_zero] at hω
  apply hω.not_gt
  exact max_lt he (max_lt he ((pi_norm_lt_iff he).mpr fun j => by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using hv j))

end ParticleReview.Shrinking
