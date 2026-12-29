module

public import ParticleTargetLaw
public import ParticleCovariance
import all InitialPathCLT

/-! # The scalar clock at the terminal bin edge

To test clearance at H, measure the first-hit time with a later cap H+1.
The centered time then has a Gaussian limit without truncation at zero. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : RankPresentation S E) {H : ℝ}

def edgeClock (H : ℝ) (n : ℕ) (ζ : RankPresentation.TargetNoise M E n) : ℝ :=
  Real.sqrt (population n) * ((P.targetHit (H+1) H n ζ : ℝ) / population n - H)

theorem measurable_edgeClock (H : ℝ) (n : ℕ) : Measurable (edgeClock P H n) :=
  ((((measurable_of_countable fun j : ℕ => (j : ℝ)).comp (P.measurable_targetHit (H+1) H n)).div_const _).sub_const _).const_mul _

theorem edgeClockCLT (hrev : S.Reversible) (hH : 0 ≤ H) :
    let f := cutTest M (r H) (fun _ => 1)
    TendstoInDistribution (edgeClock P H) atTop id P.targetLaw
      (gaussianReal 0 (refreshXiCov M S.moves H f H f).toNNReal) := by
  intro f
  let Q : Fin 1 → TargetReport E (H+1) := fun _ =>
    ⟨.threshold 0, ⟨H,hH,le_add_of_nonneg_right zero_le_one⟩, fun _ => 1,
      measurable_const, ⟨1, fun _ => abs_one.le⟩, fun _ _ => lt_add_one _⟩
  obtain ⟨hp,hd,_⟩ := targetJointCLT P hrev (by linarith : 0 ≤ H+1) Q
  let K := reportCov S (fun i => (Q i).lift P)
  have he : 0 ≤ K 0 0 ∧ (multivariateGaussian 0 K).map (fun z => z 0) =
      gaussianReal 0 (K 0 0).toNNReal := by
    simpa only [Fin.sum_univ_one,one_mul] using
      gaussian_initial_linear_form hp (fun _ : Fin 1 => 0) (fun _ => 1)
  have hk : K 0 0 = refreshXiCov M S.moves H f H f :=
    reportCov_time_time S hrev (fun i => (Q i).lift P) 0 0 rfl rfl
  have hv := hd.continuous_comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  rw [← hk]
  refine ⟨hv.forall_aemeasurable,aemeasurable_id,?_⟩
  convert! hv.tendsto using 2
  have hmap : (multivariateGaussian 0 K).map
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ∘ id) =
      gaussianReal 0 (K 0 0).toNNReal := he.2
  unfold K at hmap
  simp only [K,Measure.map_id,hmap]

end ParticleReview
