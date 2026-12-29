module

public import ParticleBandSourceGap
public import ParticleBandCompact

/-! # The observed cutoff is the common fluctuation on a compact band

Apply the exact inversion at the cutoff itself and just above it. This
allows arbitrary multiplicities at the maximum. All comparisons are on
the same stopped row, including the order used at each deletion. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking

private theorem band_inverse_close {X : ℝ → ℝ} {Q W A ε : ℝ} (he : 0 < ε)
    (hi : ∀ D, Q < D ↔ X D + W ≤ D) (hq : |Q| < A) (hw : |W| < ε/4)
    (hc : ∀ D ∈ Icc (-(A+ε)) (A+ε), |X D - X 0| < ε/4) :
    |X 0 - Q| < ε := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hq
  have h₀ := lt_of_not_ge (mt (hi Q).mpr (lt_irrefl Q))
  have h₁ := (hi (Q+ε/4)).mp (by linarith)
  have h₂ := (abs_lt.mp (hc Q ⟨by linarith,by linarith⟩)).2
  have h₃ := (abs_lt.mp (hc (Q+ε/4) ⟨by linarith,by linarith⟩)).1
  obtain ⟨hw₀,hw₁⟩ := abs_lt.mp hw
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

variable {d : ℕ} (M : Model d) {x : Point d} {δ t a : ℕ → ℝ}
variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd hbig ht

theorem band_uniform_zero (B ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ D ∈ Icc (-B) B,
      ε ≤ |bandAt M δ t n ω D - bandAt M δ t n ω 0|}) atTop (𝓝 0) :=
  band_compact_of_pointwise M (fun D =>
    band_deficit_zero M hx hδ hd hbig ht (band_offset_ratio M hδ hd hbig ht D)) B ε he

theorem band_zero_max (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ |bandAt M δ t n ω 0 - bandMax M δ t n ω|}) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg,?_⟩
  intro η hη
  obtain ⟨A,_,hA⟩ := gaussian_cutoff_band M hδ hd hbig ht (half_pos hη)
  have he' : 0 < ε/4 := by positivity
  have h := (band_weight_all M hδ hd ht he').add
    (band_uniform_zero M hx hδ hd hbig ht (A+ε) _ he')
  rw [add_zero] at h
  filter_upwards [hA,h.eventually_lt_const (half_pos hη)] with n hn hg
  refine (measureReal_mono ?_).trans_lt ((measureReal_union_le ..).trans_lt
    ((add_lt_add_of_le_of_lt hn ((measureReal_union_le ..).trans_lt hg)).trans_eq
      (add_halves η)))
  intro ω hω
  simp only [mem_union,mem_ofPred_eq]
  by_contra! hbad
  have hs := bandWidth_pos n (t n)
  change ε ≤ |bandAt M δ t n ω 0 - bandMax M δ t n ω| at hω
  apply hω.not_gt
  refine band_inverse_close (A := A)
    (W := (remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) - r (t n)) /
      bandWidth n (t n)) he (fun D => band_cutoff_iff M n ω _ (t n) D) ?_ ?_ hbad.2.2
  · unfold bandMax
    rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs]
    exact hbad.1
  · rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs]
    exact hbad.2.1

/-- Every deterministic level asymptotic to the exact crossing gives
the same signed fluctuation as the cutoff of this run. -/
theorem gaussian_band_deficit_close (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ |bandDeficit M δ t n ω (a n) - bandMax M δ t n ω|}) atTop (𝓝 0) := by
  have h := (band_deficit_zero M hx hδ hd hbig ht ha _ (half_pos he)).add
    (band_zero_max M hx hδ hd hbig ht _ (half_pos he))
  rw [add_zero] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n =>
    (measureReal_mono ?_).trans (measureReal_union_le ..)) h
  intro ω hω
  simp only [mem_union,mem_ofPred_eq]
  by_contra! hbad
  exact hω.not_gt ((abs_sub_le _ (bandAt M δ t n ω 0) _).trans_lt
    ((add_lt_add hbad.1 hbad.2).trans_eq (add_halves ε)))

/-- Simultaneously for all offsets in any compact interval, in outer probability.
The offset can be selected using the observed run. -/
theorem gaussian_band_uniform (B ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ D ∈ Icc (-B) B,
      ε ≤ |bandAt M δ t n ω D - bandMax M δ t n ω|}) atTop (𝓝 0) := by
  have h := (band_uniform_zero M hx hδ hd hbig ht B _ (half_pos he)).add
    (band_zero_max M hx hδ hd hbig ht _ (half_pos he))
  rw [add_zero] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n =>
    (measureReal_mono ?_).trans (measureReal_union_le ..)) h
  rintro ω ⟨D,hD,hω⟩
  simp only [mem_union,mem_ofPred_eq]
  by_contra! hbad
  exact hω.not_gt ((abs_sub_le _ (bandAt M δ t n ω 0) _).trans_lt
    ((add_lt_add (hbad.1 D hD) hbad.2).trans_eq (add_halves ε)))

end ParticleReview.Shrinking
