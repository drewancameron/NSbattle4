module

public import ParticleBandHighContraction
public import ParticleBandHighPrefix
public import ParticleBandHighRegion
public import ParticleBandHighNoise
import all ParticleLateCriticalEstimate
import ParticleLateSmallKernel

/-! # A common localization for the full-run error

For an intermediate mass η ≥ √a, control all indices on the good event
at scale η. Keep the two kinds of failure separate. Their thresholds
are η² for the positive total and η for the cutoff discrepancies. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking.High
open ParticleReview.Shrinking.Small (weight_cross lateConstant)
variable {d : ℕ}

theorem local_bound (M : Model d) :
    ∃ b B A D : ℝ, 0 < b ∧ 0 ≤ B ∧ 0 ≤ A ∧ 0 ≤ D ∧
    ∀ (n : ℕ) {a η : ℝ}, 1 / population n ≤ a → a ≤ η^2 → 0 < η → η ≤ b →
      ∃ E : Set (Noise M.toSamplerData n), (runLaw M.toSamplerData n).real Eᶜ ≤
        (D * (a + 1 / population n) / η^2)^12 + 2 * (A / sqrt (population n) / η)^12 ∧
        AllControl (.gaussian M) n a E (B * η) := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨C,hC,hc⟩ := gaussian_small_kernel M
  have h : Small.Kernel M C := ⟨hC,hc⟩
  obtain ⟨l,hl,hl'⟩ := start_exists C
  obtain ⟨P,hP,hp⟩ := prefix_bound M (gaussian_small_noise M) l
  obtain ⟨A,hA,ht⟩ := total_control (gaussian_small_noise M)
  obtain ⟨D,hD,hd⟩ := gaussian_small_noise M
  let L := lateConstant C A D
  have hL : 0 ≤ L := by have := h.walk.pos; unfold L lateConstant; positivity
  have hr : 0 < r l := Real.exp_pos _
  refine ⟨r l / 2,3 + 2*P + 2*L,A,D,half_pos hr,by positivity,hA,hD,?_⟩
  intro n a η hn haη hη hb
  have hN : 0 < population n := by unfold population; positivity
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hn
  let j := completed n l
  have hj : remainingWeight n j = r l := remainingWeight_integer n l
  have he : 2*η ≤ r 1 := by linarith
  have he' : 2*η ≤ 1 := he.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.le,by nlinarith⟩
  obtain ⟨k,hjk,hk,hk'⟩ := weight_cross hη (by rw [hj]; linarith : η < remainingWeight n j)
  obtain ⟨E,hpE,hE⟩ := region_exists (ht n) hη he'
    (by rw [hj]; linarith : remainingWeight n j + η ≤ r 1) hk hk' (hd n k ha').1
  refine ⟨E,hpE,?_⟩
  let Y := η + (P * η + L * η)
  have hi (R : ℝ) (hR : 0 ≤ R) (hc' : Control S n a E (R / sqrt (population n))) :
      AllControl S n a E (Y + R/2) := by
    intro f hf bf hs
    have hv := improve_inner h (ht n) hc' hA hR hD hη he ha.le haη (hn.trans haη)
      (by rwa [hj]) (by rwa [hj]) hjk hk hk' hE hf bf hs ((hd n j ha').2 hf bf hs).1
    rw [show Y + R/2 = η + (P*η + (lateConstant C A D * η + R/2)) by unfold Y L; ring]
    exact assemble bf hη (hp n k ha haη hη hb (hn.trans haη) hjk hE hf bf hs) hv
  rw [show (3+2*P+2*L)*η = 2*Y + η by unfold Y; ring]
  exact fun {f} => contract (ht n) hA hη (by unfold Y; positivity) hi (f := f)

end ParticleReview.Shrinking.High
