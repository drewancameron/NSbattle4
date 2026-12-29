module

public import ParticleBandTotal
import all ParticleLateCriticalContraction

/-! # A common good event for small tests above the mesh

Retain the localized second moments from the peak estimate. The good
event can be restricted further and the test can depend on the event
index, provided the test itself is deterministic. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking.Small
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

theorem band_control (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∃ E : Set (Noise M.toSamplerData n),
      (runLaw M.toSamplerData n).real Eᶜ ≤ η ∧
      ∀ F ⊆ E, ∀ a ≤ 2 * r (t n), Control (.gaussian M) n a F
        (B * sqrt (r (t n)) / sqrt (population n)) := by
  obtain ⟨C,b,hC,hb,h⟩ := Peak.estimate M (Peak.prefix_bound M)
  let L := max 2 (4*C/η)
  have hL : 2 ≤ L := le_max_left ..
  have hL' : 0 < L := by linarith
  have hm := (band_rank_zero M hδ hd ht).sqrt.const_mul L
  rw [sqrt_zero,mul_zero] at hm
  refine ⟨C * L,by positivity,?_⟩
  filter_upwards [hm.eventually_le_const hb,
    (band_rank_large M hδ hd hbig ht).eventually_ge_atTop 1] with n hn hcount
  let w := r (t n)
  let N := population n
  have hw : 0 < w := exp_pos _
  have hN : 0 < N := by unfold N population; positivity
  have hx : 1 / N ≤ w := (div_le_iff₀' hN).mpr hcount
  have hs : (L * sqrt w)^2 = L^2 * w := by rw [mul_pow,sq_sqrt hw.le]
  have ha : 2 * w ≤ (L * sqrt w)^2 := by
    rw [hs]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hw.le
  have hp : 1/N ≤ (L * sqrt w)^2 := hx.trans ((by linarith : w ≤ 2*w).trans ha)
  obtain ⟨E,hE,hc⟩ := h n (show 0 < 2*w by positivity) ha (by positivity) hn hp
  refine ⟨E,hE.trans ?_,?_⟩
  · have h₁ : (2*w + 1/N) / (L * sqrt w)^2 ≤ 3/L := by
      rw [hs,div_le_div_iff₀ (by positivity) hL']
      calc
        _ ≤ (3*w)*L := mul_le_mul_of_nonneg_right (by linarith) hL'.le
        _ ≤ _ := by
          linarith only [mul_le_mul_of_nonneg_right (show L ≤ L^2 by nlinarith) hw.le]
    have h₂ : 1 / (sqrt N * (L * sqrt w)) ≤ 1/L := by
      apply one_div_le_one_div_of_le hL'
      rw [mul_left_comm,← sqrt_mul hN.le]
      exact le_mul_of_one_le_right hL'.le (Real.one_le_sqrt.mpr hcount)
    apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC.le).trans
    rw [← add_div,← mul_div_assoc,div_le_iff₀ hL']
    linarith only [(div_le_iff₀ hη).mp (show 4*C/η ≤ L from le_max_right ..)]
  · intro F hF a ha' g hg bg hs' i
    have hc' : AllControl (.gaussian M) n a F (C * L * sqrt (r (t n))) := by
      rw [mul_assoc]
      intro f hf bf hf'
      obtain ⟨U,hU,hu,he⟩ := hc hf bf (fun x h => hf' x (ha'.trans h))
      exact ⟨U,hU,hu,fun ω hω => he ω (hF hω)⟩
    exact hc'.control hg bg hs' i

end ParticleReview.Shrinking.Small
