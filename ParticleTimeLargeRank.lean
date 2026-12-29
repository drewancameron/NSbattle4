module

public import ParticleTimeLargeProjection
public import ParticleTimeBandRescale
import EvidenceCentre

/-! # Large-mass limit of the rank table

Use tolerance u/(Z N) and its exact positive crossing on each original
row. At fixed u the scaled time projection gives the noisy rank tests.
When u diverges while u/(Z N) shrinks the finer time law gives Gaussian
tests. Comparing the two and removing the evidence gives the rank limit.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology

namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d) {x : Point d}

/-- At each frequency the projected rank tests approach those of the
full time Gaussian. No uniformity of the finite-mass theorem is assumed. -/
theorem large_projected_limit (hx : M.V x = 0) (hdim : 4*M.b ≤ (d:ℝ))
    (u : ℕ → Ioi (0:ℝ)) (hu : Tendsto (fun n => (u n).val) atTop atTop) (s : ℝ) :
    let c := meshPeakCoefficient M x
    let W := largeNoiseVariance M
    let v := rareCoefficient M x * timeBandStepConstant (peakExponent M)
    Tendsto (fun k => largeNoisyTest (rankLaw M (u k)) (largeRankValue M (u k)) c W s)
      atTop (𝓝 (largeTest (gaussianReal 0 (c^2*v+W).toNNReal) id s)) := by
  intro c W v
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hn (n : ℕ) : 0 < population n := by unfold population; positivity
  let D (n : ℕ) (w : Ioi (0:ℝ)) := w.val / M.evidence / population n
  have hD (n w) : 0 < D n w := div_pos (div_pos w.property hZ) (hn n)
  have hN (n w) : population n * D n w = w.val / M.evidence :=
    mul_div_cancel₀ _ (hn n).ne'
  choose τ ht hc _ using fun n w => exists_unique_evidenceCrossing M (hD n w)
  let p := peakExponent M
  let F (n : ℕ) (w : Ioi (0:ℝ)) := largeTest (runLaw M.toSamplerData n)
    (fun ω => w.val^((1:ℝ)/2-p) *
      ((population n)^p * (τ n w - firstHitTime M (D n w) n ω))) s
  let f (w : Ioi (0:ℝ)) := largeNoisyTest (rankLaw M w) (largeRankValue M w) c W s
  refine large_mass_diagonal hZ F f _ ?_ ?_ u hu
  · intro w
    have hr := div_pos w.property hZ
    have hρ : Tendsto (fun n => population n * D n w) atTop (𝓝 (w.val / M.evidence)) :=
      tendsto_const_nhds.congr fun n => (hN n w).symm
    have hcross : Crossing M (fun n => D n w) (fun n => τ n w) :=
      fun n => ⟨ht n w,hc n w⟩
    have hw := mesh_time_law M hx (fun n => hD n w) hr hρ hcross hdim
    have hm := mesh_time_moments_model M hx (fun n => hD n w) hr hρ hcross hdim
    have h := largeTest_const_mul hw hm (w.val^((1:ℝ)/2-p)) s
    rw [large_mesh_test M x hdim hr w (div_mul_cancel₀ w.val hZ.ne').symm s] at h
    exact h
  · intro w hw hd
    have hbig : Tendsto (fun n => population n * D n (w n)) atTop atTop :=
      (hw.atTop_div_const hZ).congr fun n => (hN n (w n)).symm
    have hcross : Crossing M (fun n => D n (w n)) (fun n => τ n (w n)) :=
      fun n => ⟨ht n (w n),hc n (w n)⟩
    obtain ⟨hl,hm⟩ := large_rows M hx (fun n => hD n (w n)) hd hbig hcross hdim
    have h := largeTest_tendsto hl hm s
    have he : rareCoefficient M x * ((meshPeakCoefficient M x)^2 *
        timeBandStepConstant (peakExponent M)) = c^2 * v := by
      unfold c v
      ring
    rw [he] at h
    refine h.congr fun n => ?_
    rw [hN,div_mul_cancel₀ _ hZ.ne']

/-- At every diverging sequence of positive masses, the centred rank
law converges to its Gaussian limit with both actual moments. -/
theorem large_rank (M : Model d) (x : Point d) : LargeRank M x := by
  intro hx hdim u hu p X P Q
  have hi (n) : MemLp (X n) 2 (P n) :=
    ((large_rank_memLp M hdim (u n)).sub
      (memLp_const ((u n).val^p / (p+1)))).const_mul ((u n).val^((1:ℝ)/2-p))
  have hQ : MemLp id 2 Q := memLp_id_gaussianReal' _ (by simp)
  have hv : 0 ≤ rareCoefficient M x * timeBandStepConstant (peakExponent M) := by
    have hp := peakExponent_pos M
    refine mul_nonneg (rareCoefficient_mem_Ioo M x).1.le ?_
    unfold timeBandStepConstant
    positivity
  have hW : 0 ≤ largeNoiseVariance M := mul_nonneg (sq_nonneg _) (lateVariance_pos M).le
  apply large_remove_noise (W := largeNoiseVariance M) (meshPeakCoefficient_pos M x) hi hQ
  intro s
  have h := large_projected_limit M hx hdim u hu s
  dsimp only at h
  rw [large_gaussian_test hv hW s] at h
  exact h

end ParticleReview.Shrinking.TimeClosure
