module

public import ParticleBandCutoff
public import ParticleBandMode

/-! # Inner and outer tests for moving sets above the population mesh

Center both levels at the exact fluid rank. A diverging multiple of the
square-root width covers the physical maximum with high probability. If
this multiple times the width is negligible compared with the fluid rank,
both strict cuts shrink and their entrance budgets give two tests. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ}

/-- A rank at the inner level still leaves the strict inner cut uncleared. -/
theorem band_low (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hw : Tendsto w atTop atTop) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) <
        r (t n) - w n * bandWidth n (t n)}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
    (gaussian_cutoff_band_growing M hδ hd hbig ht hw)
  intro ω h
  simp only [mem_ofPred_eq] at h ⊢
  apply le_trans _ (neg_le_abs _)
  linarith only [h]

/-- Equality with the outer level counts as failure of its strict clearance. -/
theorem band_high (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hw : Tendsto w atTop atTop) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      r (t n) + w n * bandWidth n (t n) ≤
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
    (gaussian_cutoff_band_growing M hδ hd hbig ht hw)
  intro ω h
  exact (le_sub_iff_add_le'.mpr h).trans (le_abs_self _)

/-- Relative smallness already ensures both moving levels lie in the
interval for the uniform rank estimates. -/
theorem band_sides_of_relative (hw : Tendsto w atTop atTop)
    (hw' : Tendsto (fun n => w n * bandWidth n (t n) / r (t n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      r (t n) - w n * bandWidth n (t n) ∈ Ioc (0:ℝ) (2 * r (t n)) ∧
      r (t n) + w n * bandWidth n (t n) ∈ Ioc (0:ℝ) (2 * r (t n)) := by
  filter_upwards [hw.eventually_ge_atTop 0,hw'.eventually_lt_const one_pos] with n hn h
  have hr : 0 < r (t n) := exp_pos _
  have hm := mul_nonneg hn (bandWidth_pos n (t n)).le
  have hl := (div_lt_one hr).mp h
  simp only [mem_Ioc]
  exact ⟨⟨sub_pos.mpr hl,by linarith only [hm,hr]⟩,
    ⟨add_pos_of_pos_of_nonneg hr hm,by linarith only [hl]⟩⟩

/-- Divergence of the inner entrance budget suffices for presence.
Presence requires divergence of the outer entrance budget. -/
theorem band_mode (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hw : Tendsto w atTop atTop)
    (hw' : Tendsto (fun n => w n * bandWidth n (t n) / r (t n)) atTop (𝓝 0))
    {A : ℕ → Set (Point d)} (hA : ∀ n, MeasurableSet (A n)) :
    (ModeLarge M δ (bandSet M A (fun n => r (t n) - w n * bandWidth n (t n))) →
      ModePresent M δ A) ∧
    (ModePresent M δ A →
      ModeLarge M δ (bandSet M A (fun n => r (t n) + w n * bandWidth n (t n)))) := by
  have hs := band_sides_of_relative hw hw'
  have hr := (band_rank_zero M hδ hd ht).const_mul 2
  rw [mul_zero] at hr
  have hl := squeeze_zero' (hs.mono fun _ h => h.1.1.le) (hs.mono fun _ h => h.1.2) hr
  have hu := squeeze_zero' (hs.mono fun _ h => h.2.1.le) (hs.mono fun _ h => h.2.2) hr
  exact ⟨band_inside M hA hδ hd hl (band_low M hδ hd hbig ht hw),
    band_outside M hA hδ hd hu (band_high M hδ hd hbig ht hw)⟩

end ParticleReview.Shrinking
