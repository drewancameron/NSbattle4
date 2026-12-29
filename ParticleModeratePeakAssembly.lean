module

public import ParticleLateCriticalEstimate
import all ParticleLateCriticalEstimate
import ParticleLateSmallNoise
import ParticleLateSmallKernel

/-! # Localized prefix and contraction on a common event

Both the prefix and the later increments are controlled on the event
from the intermediate cutoff argument. Only the norm bounds for their
majorants are needed on the entire sample space. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.Peak
open ParticleReview.Shrinking.Small
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {n j k : ℕ}
    {η B P : ℝ} {E : Set (Noise M.toSamplerData n)} {f : Point d → ℝ}

theorem assemble (bf : ∀ x, |f x| ≤ 1) (hη : 0 < η)
    (hp : ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
      lpNorm U 2 (runLaw M.toSamplerData n) ≤ P ∧ ∀ ω ∈ E, ∀ i ≤ j,
        Real.sqrt (population n) * |gridTotal S f n ω i - ∫ x, f x ∂M.prior| ≤ U ω)
    (hv : ∀ K ≥ k, L2Cap (runLaw M.toSamplerData n) (E.indicator (lateGap S f n j K)) B) :
    ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
      lpNorm U 2 (runLaw M.toSamplerData n) ≤ η + (P + B) ∧ ∀ ω ∈ E, ∀ i,
        Real.sqrt (population n) * |gridTotal S f n ω i - ∫ x, f x ∂M.prior| ≤ U ω := by
  let R := Real.sqrt (population n)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have ht : Tendsto (fun K => R * (2*1*remainingWeight n K)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((remainingWeight_tendsto n).const_mul (2*1)).const_mul R
  obtain ⟨K,hK,hsmall⟩ := ((eventually_ge_atTop k).and (ht.eventually_lt_const hη)).exists
  obtain ⟨U,hU,hb,hu⟩ := hp
  have hU' : L2Cap (runLaw M.toSamplerData n) U P := ⟨_,hU,hb,fun _ => le_rfl⟩
  obtain ⟨V,hV,hV',hle⟩ := (L2Cap.const _ hη.le).add (hU'.add (hv K hK))
  refine ⟨V,hV,hV',fun ω hω i => ?_⟩
  let T := gridTotal S f n ω
  let m := ∫ x, f x ∂M.prior
  have htr : R * |T i - T (min i K)| ≤ η := by
    rcases le_total i K with h|h
    · simpa only [min_eq_left h,sub_self,abs_zero,mul_zero] using hη.le
    rw [min_eq_right h]
    exact (mul_le_mul_of_nonneg_left (gridTotal_tail S bf n ω h) hR).trans hsmall.le
  apply le_trans _ (hle ω)
  dsimp only
  rw [indicator_of_mem hω]
  change R * |T i - m| ≤ _
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (T (min i K)) _) hR).trans
  rw [mul_add]
  refine add_le_add htr ?_
  rcases le_total (min i K) j with hi|hi
  · apply (hu ω hω _ hi).trans
    exact le_add_of_nonneg_right (Real.iSup_nonneg fun _ => by split <;>
      first | exact le_rfl | exact abs_nonneg _)
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (T j) _) hR).trans
  rw [mul_add,add_comm]
  have hg := le_lateGap S bf ω hi (min_le_right i K)
  rw [abs_mul,abs_of_nonneg hR] at hg
  exact add_le_add (hu ω hω j le_rfl) hg

/-- Required control up to each fixed integer horizon. -/
def PrefixBound (M : Model d) (l : ℕ) : Prop :=
  ∃ P : ℝ, 0 ≤ P ∧ ∀ (n k : ℕ) {a η : ℝ} {E : Set (Noise M.toSamplerData n)},
    0 < a → a ≤ η^2 → 0 < η → η ≤ r l / 2 → 1 / population n ≤ η^2 → completed n l ≤ k →
    Small.Region (.gaussian M) n (completed n l) k a η E →
    ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) → (∀ x, a ≤ M.mass x → f x = 0) →
      ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
        lpNorm U 2 (runLaw M.toSamplerData n) ≤ P * η ∧ ∀ ω ∈ E, ∀ i ≤ completed n l,
          Real.sqrt (population n) * |gridTotal (.gaussian M) f n ω i - ∫ x, f x ∂M.prior| ≤ U ω

theorem estimate (M : Model d) (hprefix : ∀ l, PrefixBound M l) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ (n : ℕ) {a η : ℝ}, 0 < a → a ≤ η^2 → 0 < η →
      η ≤ b → 1 / population n ≤ η^2 →
      ∃ E : Set (Noise M.toSamplerData n), (runLaw M.toSamplerData n).real Eᶜ ≤
        C * ((a + 1 / population n) / η^2 + 1 / (Real.sqrt (population n) * η)) ∧
        AllControl (.gaussian M) n a E (C * η) := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨C,hC,hc⟩ := gaussian_small_kernel M
  have h : Small.Kernel M C := ⟨hC,hc⟩
  obtain ⟨l,hl,hl'⟩ := start_exists C
  obtain ⟨P,hP,hp⟩ := hprefix l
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
  let Y := η + (P * η + L * η)
  have hi (B : ℝ) (hB : 0 ≤ B) (hc' : Control S n a E (B / Real.sqrt (population n))) :
      AllControl S n a E (Y + B/2) := by
    intro f hf bf hs
    have hv := h.improve (ht n) hc' hA hB hD hη he ha.le haη hn
      (by rwa [hj]) (by rwa [hj]) hjk hk hk' hE hf bf hs ((hd n j ha').2 hf bf hs)
    rw [show Y + B/2 = η + (P*η + (lateConstant C A D * η + B/2)) by unfold Y L; ring]
    exact Peak.assemble bf hη (hp n k ha haη hη hb hn hjk hE hf bf hs) hv
  have hu : AllControl S n a E (2*Y + η) :=
    fun {f} => contract (ht n) hA hη (by unfold Y; positivity) hi (f := f)
  intro f
  refine AllControl.weaken hu ?_
  unfold Y
  linarith only [mul_le_mul_of_nonneg_right
    (show 3+2*P+2*L ≤ W by unfold W; linarith) hη.le]

end ParticleReview.Shrinking.Peak
