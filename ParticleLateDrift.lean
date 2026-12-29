module

public import ParticleLateKernel
public import ParticleLateBound
import RefreshGaussian
import RefreshGaussianRows
import RefreshPredictionDrift

/-! # The Gaussian prediction error at a deterministic volume

Freezing the kernel at v instead of the observed maximum q costs
O(|q-v|) pointwise. The remaining change of mark is O(v) and has
zero integral on the deterministic strict cut.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {f : Point d → ℝ} {C v : ℝ}

/-- A uniform bound on the dependence on the late deterministic volume.
The other cutoff can be anywhere in the mass interval. -/
structure WalkBound (M : Model d) (C : ℝ) : Prop where
  pos : 0 < C
  change : ∀ {v q : ℝ}, 0 ≤ v → 2*v ≤ r 1 → 0 ≤ q →
    ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) → ∀ x,
      |replacementTest M q f x - replacementTest M v f x| ≤ C * |q-v|

theorem walkBound_exists (M : Model d) : ∃ C, WalkBound M C := by
  obtain ⟨D,hD,hd⟩ := late_kernel M
  have hr : 0 < r 1 := Real.exp_pos _
  refine ⟨max D (4 / r 1),lt_of_lt_of_le hD (le_max_left ..),?_⟩
  intro v q hv hv' hq f hf bf x
  rcases le_total q (r 1) with h|h
  · exact (hd ⟨hq,h⟩ ⟨hv,by linarith⟩ hf bf x).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))
  · apply (abs_sub ..).trans
    apply (add_le_add (abs_iterate_attemptTest_le M q M.T bf x)
      (abs_iterate_attemptTest_le M v M.T bf x)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith [le_abs_self (q-v)]

def moveMark (M : Model d) (f : Point d → ℝ) (v : ℝ) (x : Point d) :=
  replacementTest M v f x - f x

theorem measurable_moveMark (M : Model d) (hf : Measurable f) (v : ℝ) :
    Measurable (moveMark M f v) :=
  (measurable_iterate_attemptTest M v M.T hf).sub hf

theorem WalkBound.mark (h : WalkBound M C) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ 1) (hv : 0 ≤ v) (hs : 2*v ≤ r 1) (x : Point d) :
    |moveMark M f v x| ≤ C * v := by
  have hh := h.change hv hs le_rfl hf bf x
  rw [late_kernel_zero,zero_sub,abs_neg,abs_of_nonneg hv,abs_sub_comm] at hh
  exact hh

theorem moveMark_zero (M : Model d) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ 1) (v : ℝ) :
    ∫ x, cutTest M v (moveMark M f v) x ∂M.prior = 0 := by
  let U := {x | M.mass x < v}
  have hm : MeasurableSet U := measurableSet_lt M.measurable_mass measurable_const
  have hi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ bf)
  have hj : Integrable (replacementTest M v f) M.prior :=
    .of_bound (measurable_iterate_attemptTest M v M.T hf).aestronglyMeasurable 1
      (ae_of_all _ (abs_iterate_attemptTest_le M v M.T bf))
  change (∫ x, U.indicator (replacementTest M v f - f) x ∂M.prior) = 0
  rw [integral_indicator hm]
  simp only [Pi.sub_apply]
  rw [integral_sub (hj.integrableOn (s := U)) hi.integrableOn,
    integral_replacementTest_restrict M v hf bf,sub_self]

theorem WalkBound.drift (h : WalkBound M C) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ 1) (n i : ℕ) (ω : Noise M.toSamplerData n)
    (hs : 2 * remainingWeight n i ≤ r 1) :
    let S := RefreshSchedule.gaussian M
    let v := remainingWeight n i
    |predictiveGap S f n ω i| ≤
      (2 / population n + |S.liveMean n ω i (moveMark M f v)|) +
        C * |S.currentMass n ω i - v| := by
  intro S v
  let q := S.currentMass n ω i
  let P := survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 f
  let L := S.liveMean n ω i
  have hP : |P - L (replacementTest M q f)| ≤ 2 / population n := by
    have ht := S.abs_survivorRefreshMean_sub_liveProduct n ω i bf
    rw [mul_one,show refreshProduct M S.moves q f = replacementTest M q f by
      rw [show S.moves = _ from RefreshSchedule.gaussian_moves M,
        refreshProduct_gaussian_eq_replacementTest M _ _ hf bf]] at ht
    exact ht
  have hL (u w : Point d → ℝ) :
      L (fun x => u x - w x) = L u - L w := by
    simp only [L,RefreshSchedule.liveMean,Finset.sum_sub_distrib,sub_div]
  have hR : |L (replacementTest M q f) - L (replacementTest M v f)| ≤ C * |q-v| := by
    rw [← hL]
    exact abs_liveMean S (h.change (show 0 ≤ v from (Real.exp_pos _).le) hs
      (S.currentMass_bounds n ω i).1 hf bf) n ω i
  change |P - L f| ≤ (2 / population n + |L (fun x => replacementTest M v f x - f x)|) + _
  rw [hL]
  exact (abs_sub_le _ (L (replacementTest M q f)) _).trans
    ((add_le_add hP ((abs_sub_le _ (L (replacementTest M v f)) _).trans
      (add_le_add hR le_rfl))).trans_eq (by ring))

end ParticleReview.Shrinking
