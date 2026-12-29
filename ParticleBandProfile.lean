module

public import ParticleBandAgreement

/-! # Uniform profile of the live labels near the cutoff

The labels at and above a level include all ties there. Recentering at
the observed maximum leaves a deterministic profile, even at offset zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ}
variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd hbig ht

/-- The whole scaled live profile on any bounded interval agrees in outer
probability with the positive part of the distance below the observed maximum. -/
theorem gaussian_band_layers_uniform (B ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ D ∈ Icc (-B) B,
      ε ≤ |bandLayer M δ t n ω D - max 0 (bandMax M δ t n ω - D)|}) atTop (𝓝 0) := by
  have h := (band_fraction M hδ hd ht (half_pos he)).add
    (gaussian_band_uniform M hx hδ hd hbig ht B _ (half_pos he))
  rw [add_zero] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n =>
    (measureReal_mono ?_).trans (measureReal_union_le ..)) h
  rintro ω ⟨D,hD,hω⟩
  let a := r (t n) + D * bandWidth n (t n)
  let k := stopIndex M.toSamplerData n ω (δ n)
  let X := bandAt M δ t n ω D
  let Q := bandMax M δ t n ω
  have hw := bandWidth_pos n (t n)
  have hid : X - D = (r (t n) - gridTotal (.gaussian M) (rankMark M a) n ω k) /
      bandWidth n (t n) := by
    change (a - gridTotal (.gaussian M) (rankMark M a) n ω k) / bandWidth n (t n) - D = _
    rw [div_sub' hw.ne']
    unfold a
    ring_nf
  have hmax : |max 0 (X - D) - max 0 (Q - D)| ≤ |X - Q| := by
    have h' := abs_max_sub_max_le_abs (X-D) (Q-D) 0
    rwa [max_comm,max_comm (Q-D),sub_sub_sub_cancel_right] at h'
  by_cases hg : ε/2 ≤ |X - Q|
  · exact Or.inr ⟨D,hD,hg⟩
  refine Or.inl ⟨a,?_⟩
  change ε/2 ≤ |bandLayer M δ t n ω D - max 0 ((r (t n) -
    gridTotal (.gaussian M) (rankMark M a) n ω k) / bandWidth n (t n))|
  rw [← hid]
  refine le_of_not_gt fun hbad => hω.not_gt ((abs_sub_le _ (max 0 (X-D)) _).trans_lt ?_)
  exact (add_lt_add hbad (hmax.trans_lt (not_le.mp hg))).trans_eq (add_halves ε)

/-- Observe levels at the random maximum plus D band widths. The profile converges
uniformly on compact intervals in outer probability, including at D = 0. -/
theorem gaussian_band_edge (B ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ D ∈ Icc (-B) B,
      ε ≤ |bandLayer M δ t n ω (bandMax M δ t n ω + D) - max 0 (-D)|}) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg,?_⟩
  intro η hη
  obtain ⟨A,_,hA⟩ := gaussian_cutoff_band M hδ hd hbig ht (half_pos hη)
  have h := gaussian_band_layers_uniform M hx hδ hd hbig ht (A+B) ε he
  filter_upwards [hA,h.eventually_lt_const (half_pos hη)] with n hn hg
  refine (measureReal_mono ?_).trans_lt ((measureReal_union_le ..).trans_lt
    ((add_lt_add_of_le_of_lt hn hg).trans_eq (add_halves η)))
  rintro ω ⟨D,hD,hω⟩
  refine or_iff_not_imp_left.mpr fun hbad => ?_
  have hq : |bandMax M δ t n ω| < A := by
    unfold bandMax
    rw [abs_div,abs_of_pos (bandWidth_pos ..),div_lt_iff₀ (bandWidth_pos ..)]
    exact not_le.mp hbad
  obtain ⟨hl,hu⟩ := abs_lt.mp hq
  refine ⟨bandMax M δ t n ω + D,⟨by linarith [hD.1],by linarith [hD.2]⟩,?_⟩
  simpa only [sub_add_cancel_left] using hω

/-- The fraction tied at the current maximum, multiplied by √(Nr), tends to zero. -/
theorem gaussian_band_ties (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ε ≤
      |sqrt (population n * r (t n)) * (1 - liveMean M.toSamplerData n ω
        (stopIndex M.toSamplerData n ω (δ n)) (rankMark M (currentMass M n ω
          (stopIndex M.toSamplerData n ω (δ n)))))|}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
    (gaussian_band_edge M hx hδ hd hbig ht 0 ε he)
  intro ω hω
  refine ⟨0,⟨by simp,le_rfl⟩,?_⟩
  simpa only [mem_ofPred_eq,bandLayer,bandMax,add_zero,neg_zero,max_self,sub_zero,
    div_mul_cancel₀ _ (bandWidth_pos n (t n)).ne',add_sub_cancel] using hω

end ParticleReview.Shrinking
