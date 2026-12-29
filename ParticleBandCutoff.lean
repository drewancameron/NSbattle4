module

public import ParticleBandBridge
public import ParticleBandGeometry
public import ParticleBandTotal
public import ParticleBandWeight

/-! # The physical cutoff band above the population mesh

Two deterministic strict cuts control the maximum simultaneously at
every event whose assigned weight is in the central window. The stopping
decision needs no conditioning or independence. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ}

theorem band_window (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω | ∃ k,
      |remainingWeight n k - r (t n)| < bandWidth n (t n) ∧
      A * bandWidth n (t n) ≤ |currentMass M n ω k - r (t n)|} ≤ η := by
  obtain ⟨B,hB,h⟩ := band_total M hδ hd hbig ht (half_pos hη)
  let A := B+2
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A+1,by positivity,?_⟩
  filter_upwards [h,band_levels (band_rank_large M hδ hd hbig ht) A ha] with n hn hs
  have hl := hn _ hs.1
  have hu := hn _ hs.2
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hl hu).trans_eq (add_halves η)))
  rintro ω ⟨k,hv,hq⟩
  by_contra hb
  have hw := bandWidth_pos n (t n)
  have hc := band_bridge M ω k hw (show B+1 < A by unfold A; linarith) hv
    (lt_of_not_ge fun h => hb (Or.inl ⟨k,h⟩)) (lt_of_not_ge fun h => hb (Or.inr ⟨k,h⟩))
  apply hq.not_gt
  exact abs_lt.mpr (by constructor <;> linarith only [hc.1,hc.2,hw])

/-- At the first strict uncapped hit the physical maximum is within a
tight multiple of √(r/N) of the exact deterministic rank r. -/
theorem gaussian_cutoff_band (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      A * bandWidth n (t n) ≤
        |currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)|} ≤ η := by
  obtain ⟨A,hA,h⟩ := band_window M hδ hd hbig ht (half_pos hη)
  refine ⟨A,hA,?_⟩
  have hv := band_weight_all M hδ hd ht zero_lt_one
  simp only [one_mul] at hv
  filter_upwards [h,hv.eventually_le_const (half_pos hη)] with n hn hw
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hw hn).trans_eq (add_halves η)))
  exact fun ω hω => or_iff_not_imp_left.mpr fun h' => ⟨_,lt_of_not_ge h',hω⟩

/-- Any diverging deterministic multiple of the band covers the maximum
with probability tending to one. -/
theorem gaussian_cutoff_band_growing (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hw : Tendsto w atTop atTop) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      w n * bandWidth n (t n) ≤
        |currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)|}) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg,?_⟩
  intro η hη
  obtain ⟨A,_,h⟩ := gaussian_cutoff_band M hδ hd hbig ht (half_pos hη)
  filter_upwards [h,hw.eventually_ge_atTop A] with n hn hw'
  exact lt_of_le_of_lt ((measureReal_mono fun _ hω =>
    (mul_le_mul_of_nonneg_right hw' (bandWidth_pos ..).le).trans hω).trans hn) (half_lt_self hη)

end ParticleReview.Shrinking
