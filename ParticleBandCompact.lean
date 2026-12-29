module

public import ParticleBandShared
import ParticleMeshIntervalLaplace

/-! # Uniform comparison of stopped deficits on a compact interval of offsets

The completed strict total is nondecreasing in the rank on every stream.
The scaled deficit can therefore rise by at most the offset increment,
even across a tie. Two fixed endpoints per covering interval suffice
for an outer probability bound over all offsets in the interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- A one-sided increment bound at the common physical stop. -/
theorem bandAt_sub_le (δ t : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    {D E : ℝ} (hDE : D ≤ E) :
    bandAt M δ t n ω E - bandAt M δ t n ω D ≤ E - D := by
  have hw := bandWidth_pos n (t n)
  have hn : 0 < population n := by unfold population; positivity
  have hr : r (t n) + D * bandWidth n (t n) ≤ r (t n) + E * bandWidth n (t n) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hDE hw.le)
  have hm := meshTotal_mono M (mul_le_mul_of_nonneg_right hr hn.le) n ω
    (stopIndex M.toSamplerData n ω (δ n))
  simp only [meshTotal,mul_div_cancel_right₀ _ hn.ne',mul_le_mul_iff_right₀ hn] at hm
  unfold bandAt bandDeficit
  rw [← sub_div,div_le_iff₀ hw]
  linarith only [hm]

/-- Pointwise agreement in probability implies simultaneous agreement
on every compact interval. The event need not be assumed measurable. -/
theorem band_compact_of_pointwise
    (h : ∀ D : ℝ, ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ε ≤ |bandAt M δ t n ω D - bandAt M δ t n ω 0|}) atTop (𝓝 0))
    (B ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ∃ D ∈ Icc (-B) B, ε ≤ |bandAt M δ t n ω D - bandAt M δ t n ω 0|})
      atTop (𝓝 0) := by
  obtain ⟨A,_,hf,hcov⟩ := (isCompact_Icc : IsCompact (Icc (-B) B)).finite_cover_balls
    (show 0 < ε / 4 by positivity)
  let F := hf.toFinset
  let G := F.image (fun s => s - ε / 4) ∪ F.image (fun s => s + ε / 4)
  let bad := fun n D => {ω | ε / 2 ≤ |bandAt M δ t n ω D - bandAt M δ t n ω 0|}
  have hs : Tendsto (fun n => ∑ D ∈ G, (runLaw M.toSamplerData n).real (bad n D))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum G (fun D _ => h D (ε / 2) (half_pos he))
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n =>
    (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le G (bad n))) hs
  rintro ω ⟨D,hD,hω⟩
  obtain ⟨s,hs,hd⟩ := mem_iUnion₂.mp (hcov hD)
  have hF : s ∈ F := hf.mem_toFinset.mpr hs
  have hd' := abs_lt.mp ((Real.dist_eq D s).symm.trans_lt (Metric.mem_ball.mp hd))
  apply mem_iUnion₂.mpr
  rcases le_abs.mp hω with hpos | hneg
  · refine ⟨s - ε / 4,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hF),?_⟩
    have hl := bandAt_sub_le M δ t n ω (show s - ε / 4 ≤ D by linarith only [hd'.1])
    simp only [bad,mem_ofPred_eq]
    apply le_trans _ (le_abs_self _)
    linarith only [hpos,hl,hd'.2]
  · refine ⟨s + ε / 4,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hF),?_⟩
    have hu := bandAt_sub_le M δ t n ω (show D ≤ s + ε / 4 by linarith only [hd'.2])
    simp only [bad,mem_ofPred_eq]
    apply le_trans _ (neg_le_abs _)
    linarith only [hneg,hu,hd'.1]

end ParticleReview.Shrinking
