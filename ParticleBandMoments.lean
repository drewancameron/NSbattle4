module

public import ParticleBandJoint
public import ParticleBandMomentMax
public import ParticleBandMomentDeficit
public import ParticleBandMomentProduct
import PhysicalCutoffDrift

/-! # Actual second moments at the first strict hit above the mesh

Use the original Gaussian row after replacement, the exact crossing
rank and the band width. The maximum and each strict deficit have
the same limiting second moment and agree in quadratic mean on the
same run. The bounds needed for integrability on any individual row
allow arbitrary values of the deterministic levels on early rows.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t a : ℕ → ℝ}

theorem bandMax_bound (δ t : ℕ → ℝ) (n : ℕ) :
    ∃ B : ℝ, ∀ ω, |bandMax M δ t n ω| ≤ B := by
  refine ⟨(1 + |r (t n)|) / bandWidth n (t n),fun ω => ?_⟩
  have h := currentMass_bounds M n ω (stopIndex M.toSamplerData n ω (δ n))
  rw [bandMax,abs_div,abs_of_pos (bandWidth_pos ..)]
  exact div_le_div_of_nonneg_right
    ((abs_sub ..).trans (add_le_add ((abs_of_nonneg h.1).le.trans h.2) le_rfl))
    (bandWidth_pos ..).le

theorem bandDeficit_bound (δ t : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    ∃ B : ℝ, ∀ ω, |bandDeficit M δ t n ω a| ≤ B := by
  refine ⟨(|a| + 1) / bandWidth n (t n),fun ω => ?_⟩
  rw [bandDeficit,abs_div,abs_of_pos (bandWidth_pos ..)]
  exact div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add le_rfl
    (abs_gridTotal (.gaussian M) (rankMark_bound M a) n ω _))) (bandWidth_pos ..).le

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1))

include hx hδ hd hbig ht

/-- Bias, second moment and actual variance of the scaled maximum. -/
theorem gaussian_band_max_moments :
    Tendsto (fun n => ∫ ω, bandMax M δ t n ω ∂runLaw M.toSamplerData n) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ ω, bandMax M δ t n ω ^ 2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 (rareCoefficient M x)) ∧
    Tendsto (fun n => variance (bandMax M δ t n) (runLaw M.toSamplerData n))
      atTop (𝓝 (rareCoefficient M x)) := by
  obtain ⟨C,_,hC⟩ := band_max_tail M hδ hd hbig ht
  simpa only [Real.coe_toNNReal _ (rareCoefficient_mem_Ioo M x).1.le] using
    band_gaussian_moments (X := bandMax M δ t) (gaussian_band_cutoff M hx hδ hd hbig ht)
      (bandMax_bound M δ t) hC

include ha

/-- Bias, second moment and actual variance of a strict-total deficit
at any deterministic level asymptotic to the exact crossing rank. -/
theorem gaussian_band_deficit_moments :
    Tendsto (fun n => ∫ ω, bandDeficit M δ t n ω (a n) ∂runLaw M.toSamplerData n) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ ω, bandDeficit M δ t n ω (a n) ^ 2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 (rareCoefficient M x)) ∧
    Tendsto (fun n => variance (fun ω => bandDeficit M δ t n ω (a n)) (runLaw M.toSamplerData n))
      atTop (𝓝 (rareCoefficient M x)) := by
  obtain ⟨C,_,hC⟩ := band_deficit_tail M hδ hd hbig ht ha
  simpa only [Real.coe_toNNReal _ (rareCoefficient_mem_Ioo M x).1.le] using
    band_gaussian_moments (X := fun n ω => bandDeficit M δ t n ω (a n))
      (gaussian_band_deficit M hx hδ hd hbig ht ha) (fun n => bandDeficit_bound M δ t n (a n)) hC

/-- Second moments under the actual row laws, with no centering by
empirical expectations or restriction on the hitting event. -/
theorem gaussian_band_second_moments :
    Tendsto (fun n => ∫ ω, bandMax M δ t n ω ^ 2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 (rareCoefficient M x)) ∧
    Tendsto (fun n => ∫ ω, bandDeficit M δ t n ω (a n) ^ 2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 (rareCoefficient M x)) :=
  ⟨(gaussian_band_max_moments M hx hδ hd hbig ht).2.1,
    (gaussian_band_deficit_moments M hx hδ hd hbig ht ha).2.1⟩

/-- Agreement in quadratic mean retains the coupling of the two statistics. -/
theorem gaussian_band_agreement_L2 :
    Tendsto (fun n => ∫ ω, (bandDeficit M δ t n ω (a n) - bandMax M δ t n ω)^2
      ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := band_deficit_tail M hδ hd hbig ht ha
  obtain ⟨D,_,hD⟩ := band_max_tail M hδ hd hbig ht
  exact band_second_sub_zero (fun n => bandDeficit_measurable M δ t n (a n))
    (bandMax_measurable M δ t) (fun n => bandDeficit_bound M δ t n (a n))
    (bandMax_bound M δ t) hC hD (gaussian_band_deficit_close M hx hδ hd hbig ht ha)

/-- The mixed second moment at the same strict hit. -/
theorem gaussian_band_product :
    Tendsto (fun n => ∫ ω, bandDeficit M δ t n ω (a n) * bandMax M δ t n ω
      ∂runLaw M.toSamplerData n) atTop (𝓝 (rareCoefficient M x)) :=
  band_product_limit (fun n => bandDeficit_measurable M δ t n (a n))
    (bandMax_measurable M δ t) (fun n => bandDeficit_bound M δ t n (a n))
    (bandMax_bound M δ t) (gaussian_band_deficit_moments M hx hδ hd hbig ht ha).2.1
    (gaussian_band_max_moments M hx hδ hd hbig ht).2.1
    (gaussian_band_agreement_L2 M hx hδ hd hbig ht ha)

/-- Every entry of the second moment matrix for strict deficits has
the same limit, including for distinct moving levels. -/
theorem gaussian_band_deficit_product {b : ℕ → ℝ}
    (hb : Tendsto (fun n => b n / r (t n)) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ ω, bandDeficit M δ t n ω (a n) * bandDeficit M δ t n ω (b n)
      ∂runLaw M.toSamplerData n) atTop (𝓝 (rareCoefficient M x)) := by
  have hma n := bandDeficit_measurable M δ t n (a n)
  have hmb n := bandDeficit_measurable M δ t n (b n)
  have hba n := bandDeficit_bound M δ t n (a n)
  have hbb n := bandDeficit_bound M δ t n (b n)
  refine band_product_limit hma hmb hba hbb
    (gaussian_band_deficit_moments M hx hδ hd hbig ht ha).2.1
    (gaussian_band_deficit_moments M hx hδ hd hbig ht hb).2.1 ?_
  obtain ⟨_,_,hA⟩ := band_deficit_tail M hδ hd hbig ht ha
  obtain ⟨_,_,hB⟩ := band_deficit_tail M hδ hd hbig ht hb
  refine band_second_sub_zero hma hmb hba hbb hA hB ?_
  intro ε he
  have h := (gaussian_band_deficit_close M hx hδ hd hbig ht ha _ (half_pos he)).add
    (gaussian_band_deficit_close M hx hδ hd hbig ht hb _ (half_pos he))
  rw [add_zero] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n =>
    (measureReal_mono ?_).trans (measureReal_union_le ..)) h
  intro ω hω
  simp only [mem_union,mem_ofPred_eq]
  by_contra! hbad
  have hrev := hbad.2
  rw [abs_sub_comm] at hrev
  exact hω.not_gt ((abs_sub_le _ (bandMax M δ t n ω) _).trans_lt
    ((add_lt_add hbad.1 hrev).trans_eq (add_halves ε)))

end ParticleReview.Shrinking
