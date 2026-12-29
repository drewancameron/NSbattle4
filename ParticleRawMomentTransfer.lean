module

public import ParticleRawJointDefs
import all FullObservationMoments

/-! # Moving products and path moments under the raw oracle covariance -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology
namespace ParticleReview
variable {d m l : ℕ} {H : ℝ} {M : Model d} {κ : ℝ} (S : AdaptiveRule M)

private theorem raw_mean_zero_of_gaussian_path (M : Model d) (F : Tests M m l)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) (hg : RawGaussianLaw M κ F H ν)
    (t : ClockInterval H) (c : Coord m l) : (∫ w, pathValue w t c ∂ν.toMeasure) = 0 := by
  have h := (hg.2 1 (fun _ => t) (fun _ => c) (fun _ => 1)).2
  simp only [Fin.sum_univ_one,one_mul] at h
  have hm : Measurable (fun w : LimitPaths H (Coord m l) => w t c) :=
    (show Continuous (fun w : LimitPaths H (Coord m l) => w t c) from
      (continuous_apply c).comp (continuous_eval_const t)).measurable
  have he := integral_id_gaussianReal (μ := 0) (v := (rawJointCov M κ F t c t c).toNNReal)
  rw [← h,integral_map hm.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable] at he
  simpa [pathValue,t.2] using he

theorem raw_pathMoments_of_uniform_approximation (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) (hg : RawGaussianLaw M κ F H ν)
    (W : (n : ℕ) → Noise M.toSamplerData n → ℝ → Coord m l → ℝ)
    (hW : ∀ n (t : ClockInterval H), Measurable (fun ω => W n ω t))
    (hb : ∀ n ω, BddAbove (range fun t : ClockInterval H => ‖W n ω t‖))
    (hm : ∀ n, Measurable (fun ω => pathSup H (W n ω)))
    (hr : ∀ j : ℕ, ∃ B : ℝ, ∀ n,
      Integrable (fun ω => pathSup H (W n ω) ^ j) (runLaw M.toSamplerData n) ∧
      (∫ ω, pathSup H (W n ω) ^ j ∂runLaw M.toSamplerData n) ≤ B)
    (X : (n : ℕ) → Noise M.toSamplerData n → LimitPaths H (Coord m l))
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν.toMeasure)
    (hmX : ∀ n, Measurable (X n)) (E : (n : ℕ) → Noise M.toSamplerData n → ℝ)
    (hmE : ∀ n, Measurable (E n)) (hiE : ∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n))
    (htE : Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0))
    (hclose : ∀ n ω (t : ClockInterval H), ‖W n ω t - X n ω t‖ ≤ E n ω) :
    RawJointPathMoments M κ F H W ν := by
  have hs : TendstoInDistribution (fun n ω => pathSup H (W n ω)) atTop
      (fun w => pathSup H (pathValue w)) (runLaw M.toSamplerData) ν.toMeasure := by
    have hn := hX.continuous_comp (g := fun x => ‖x‖) continuous_norm
    have h := perturbation_of_row_L2 hn hm (fun n => (hmX n).norm) hmE hiE htE
      (fun n ω => sup_difference_le hH (W n ω) (X n ω) (hb n ω) (hclose n ω))
    exact h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun w => (pathValue_sup_eq_norm w).symm)
  have hpow (p : ℕ) :
      Integrable (fun w => pathSup H (pathValue w) ^ p) ν.toMeasure ∧
      Tendsto (fun n => ∫ ω, pathSup H (W n ω) ^ p ∂runLaw M.toSamplerData n) atTop
        (𝓝 (∫ w, pathSup H (pathValue w) ^ p ∂ν.toMeasure)) := by
    obtain ⟨B,hB⟩ := hr (p*2)
    exact integral_tendsto_of_dist_and_row_sq_bound (hs.continuous_comp (continuous_id.pow p))
      (B := B) (fun n => by simpa only [Function.comp_apply, ← pow_mul] using hB n)
  have he := evaluationMoments_of_moving_product_clt (W := W) (Q := ν) (K := rawJointCov M κ F)
    hb hr (fun p => (hpow p).1)
    (fun _ => moving_product_of_uniform_approximation hH (runLaw M.toSamplerData) ν W X
      hW hX hmX E hmE hiE htE hclose)
    (raw_mean_zero_of_gaussian_path M F ν hg) hg.1
  exact ⟨fun n j => ((hr j).choose_spec n).1, fun j => (hpow j).1,
    fun k _ => ⟨_,fun n => ((hr (2*k)).choose_spec n).2⟩, fun j _ => (hpow j).2,
    he.mixed,he.uniformMean,he.uniformCov⟩

end ParticleReview
