module

public import ParticleLateCriticalContraction
import ParticleLateSmallNoise
import ParticleLateSmallKernel

/-! # Uniform localized estimates for Gaussian completed totals

For marks on a strict inner cut of mass a, choose any small volume η
dominating √a and the inverse square root of the population. Outside
a single exceptional set each mark admits a row L² majorant for its
root-population error over every completed event, at the cost of
the fixed-prefix localized modulus plus η.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
open ParticleReview.Shrinking.Small
variable {d : ℕ}

private theorem start_exists (C : ℝ) :
    ∃ l : ℕ, 2*r l ≤ r 1 ∧ r l * C ≤ 1/2 := by
  have ht : Tendsto (fun l : ℕ => r l) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h1 := ht.const_mul 2
  have h2 := ht.mul_const C
  rw [mul_zero] at h1
  rw [zero_mul] at h2
  obtain ⟨l,hl,hc⟩ := ((h1.eventually_lt_const (show 0 < r 1 from Real.exp_pos _)).and
    (h2.eventually_lt_const (by norm_num : (0:ℝ) < 1/2))).exists
  exact ⟨l,hl.le,hc.le⟩

theorem gaussian_small_cut_estimate (M : Model d) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ (n : ℕ) {a η : ℝ}, 0 < a → a ≤ η^2 → 0 < η →
      η ≤ b → 1 / population n ≤ η^2 →
      ∃ E : Set (Noise M.toSamplerData n), (runLaw M.toSamplerData n).real Eᶜ ≤
        C * ((a + 1 / population n) / η^2 + 1 / (Real.sqrt (population n) * η)) ∧
        ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
          (∀ x, a ≤ M.mass x → f x = 0) →
          ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
            lpNorm U 2 (runLaw M.toSamplerData n) ≤
              C * (sourcePsi (wordDifferenceRadius M 1 (2*a)) + sourceRho n + η) ∧
            ∀ ω ∈ E, ∀ k, Real.sqrt (population n) *
              |gridTotal (.gaussian M) f n ω k - ∫ x, f x ∂M.prior| ≤ U ω := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨C,hC,hc⟩ := gaussian_small_kernel M
  have h : Small.Kernel M C := ⟨hC,hc⟩
  obtain ⟨l,hl,hl'⟩ := start_exists C
  obtain ⟨P,hP,hp⟩ := prefix_bound S h.walk.schedule.rev l
  obtain ⟨D,hD,hd⟩ := gaussian_small_noise M
  obtain ⟨A,hA,ht⟩ := gaussian_total_control M
  let L := lateConstant C A D
  let W := 3 + D + 2*A + 2*P + 2*L
  have hL : 0 ≤ L := by have := h.walk.pos; unfold L lateConstant; positivity
  have hr : 0 < r l := Real.exp_pos _
  refine ⟨W,r l / 2,by unfold W; positivity,half_pos hr,?_⟩
  intro n a η ha haη hη hb hn
  let j := completed n l
  have hj : remainingWeight n j = r l := remainingWeight_integer n l
  have he : 2*η ≤ r 1 := by linarith
  have he' : η ≤ 1 := by linarith [show r 1 ≤ 1 from Real.exp_le_one_iff.mpr (by norm_num)]
  have hae : a ≤ η := by nlinarith
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.le,hae.trans he'⟩
  obtain ⟨k,hjk,hk,hk'⟩ := weight_cross hη (by rw [hj]; linarith : η < remainingWeight n j)
  obtain ⟨E,hpE,hE⟩ := region_exists (ht n) hη
    (he.trans (Real.exp_le_one_iff.mpr (by norm_num)))
    (by rw [hj]; linarith : remainingWeight n j + η ≤ r 1) hk hk' (hd n k ha').1
  have hN : 0 < population n := by unfold population; positivity
  refine ⟨E,hpE.trans ?_,?_⟩
  · rw [mul_add W]
    exact add_le_add (mul_le_mul_of_nonneg_right (by unfold W; linarith) (by positivity))
      (mul_le_mul_of_nonneg_right (by unfold W; linarith) (by positivity))
  let ρ := Small.scale M n a
  have hρ : 0 ≤ ρ := scale_nonneg ..
  let Y := η + (P * ρ + L * η)
  have hi (B : ℝ) (hB : 0 ≤ B) (hc' : Control S n a E (B / Real.sqrt (population n))) :
      AllControl S n a E (Y + B/2) := by
    intro f hf bf hs
    have hv := h.improve (ht n) hc' hA hB hD hη he ha.le haη hn
      (by rwa [hj]) (by rwa [hj]) hjk hk hk' hE hf bf hs ((hd n j ha').2 hf bf hs)
    rw [show Y + B/2 = η + (P*ρ + (lateConstant C A D * η + B/2)) by unfold Y L; ring]
    exact assemble bf hη (hp n ha (hae.trans hb) hf bf hs) hv
  have hu : AllControl S n a E (2*Y + η) :=
    fun {f} => contract (ht n) hA hη (by unfold Y; positivity) hi (f := f)
  have hw : 2*Y + η ≤ W * (ρ + η) := by
    rw [mul_add W]
    unfold Y
    linarith only [mul_le_mul_of_nonneg_right (show 2*P ≤ W by unfold W; linarith) hρ,
      mul_le_mul_of_nonneg_right (show 3+2*L ≤ W by unfold W; linarith) hη.le]
  intro f
  exact AllControl.weaken hu hw

end ParticleReview.Shrinking
