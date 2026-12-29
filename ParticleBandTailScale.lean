module

public import ParticleBandTailDrift
public import ParticleLateCriticalVariation

/-! # Cost of the two late windows

For starting weight v and crossing rank w, put u = √(v w). The
fraction bound b satisfies v b = 3u. After multiplication by √N
all contributions cost at most a constant times u. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking.Small

def bandConstant (C A B D : ℝ) := 2*D + 6 + C*B + 22*C*A + 28*C

private theorem band_cost_scale {A B C D N R u v w b a : ℝ}
    (hR : 0 < R) (hN : R^2 = N)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hv' : v ≤ 1)
    (hw : 0 < w) (hs : u^2 = v*w) (hb : v*b = 3*u) (ha : a ≤ 2*w)
    (hn : 1/N ≤ u^2) :
    D * sqrt ((a + 1/N)*v) + R *
      ((v * (2/N + C * (B*sqrt w/R + b * (A/R + A/R))) + 2*b*C * (2*v * (A/R + 2/N))) +
       (u * (2/N + C * (A/R + A/R)) + C * (2*u * (A/R + 2/N)))) + 2/R ≤
      bandConstant C A B D * u := by
  have hN0 : 0 < N := hN ▸ sq_pos_of_pos hR
  have hx : 2/R ≤ 2*u := by
    have hf : 1/R ≤ u := by
      apply (sq_le_sq₀ (by positivity) hu.le).mp
      rwa [div_pow,one_pow,hN]
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hf zero_le_two
  have hw' : 1/N ≤ w := hn.trans (hs.le.trans (mul_le_of_le_one_left hw.le hv'))
  have hnoise : sqrt ((a + 1/N)*v) ≤ 2*u := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [hs,mul_le_mul_of_nonneg_right
      (show a + 1/N ≤ 3*w by linarith) hv.le,sq_nonneg u]
  have hbase : v*sqrt w ≤ u := by
    apply (sq_le_sq₀ (by positivity) hu.le).mp
    rw [mul_pow,sq_sqrt hw.le,hs]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hw.le
  have hr : R * (2/N) = 2/R := by rw [← hN]; field_simp
  simp only [mul_add R,mul_left_comm R v,mul_left_comm R b,mul_left_comm R (2*b*C),mul_left_comm R u,
    mul_left_comm R C,mul_left_comm R (2*u),mul_left_comm R (2*v),hr,mul_div_cancel₀ _ hR.ne']
  have hx' : 2/R ≤ 2 := hx.trans (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hnoise hD
  have h₂ := mul_le_mul_of_nonneg_left hbase (mul_nonneg hC hB)
  have h₃ := mul_le_of_le_one_left (by positivity : 0 ≤ 2/R) hv'
  have h₄ := mul_le_mul_of_nonneg_left hx' hu.le
  have h₅ := mul_le_mul_of_nonneg_left hx' (mul_nonneg hC hu.le)
  have h₆ := congrArg (fun x => x*C*A) hb
  have h₇ := congrArg (fun x => x*C*(2/R)) hb
  unfold bandConstant
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,hx]

variable {d : ℕ} {M : Model d} {n j k : ℕ} {a b u w A B C D : ℝ}
    {E : Set (Noise M.toSamplerData n)} {f : Point d → ℝ}

theorem Kernel.band_variation (h : Kernel M C)
    (ht : TotalControl (.gaussian M) n (A / sqrt (population n)))
    (hc : Control (.gaussian M) n a E (B * sqrt w / sqrt (population n)))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hu : 0 < u) (hu' : u < remainingWeight n j) (hw : 0 < w)
    (hs : u^2 = remainingWeight n j * w)
    (hb : remainingWeight n j * b = 3*u) (hb' : b ≤ 1) (hb0 : 0 < b)
    (ha : 0 ≤ a) (ha' : a ≤ 2*w) (hn : 1 / population n ≤ u^2)
    (hj : 2 * remainingWeight n j ≤ r 1) (hjk : j ≤ k)
    (hk : u < remainingWeight n k) (hk' : remainingWeight n (k+1) ≤ u)
    (hstart : ∀ ω ∈ E, (RefreshSchedule.gaussian M).currentMass n ω j ≤ 2 * remainingWeight n j)
    (hm : ∀ ω ∈ E, ∀ i ≤ k, a ≤ (RefreshSchedule.gaussian M).currentMass n ω i ∧
      (RefreshSchedule.gaussian M).liveMean n ω i (rankMark M a) ≤ b)
    (hstop : ∀ ω ∈ E, (RefreshSchedule.gaussian M).currentMass n ω (k+1) ≤ 2*u)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (hf' : ∀ x, a ≤ M.mass x → f x = 0)
    (hnoise : L2Cap (runLaw M.toSamplerData n) (lateNoiseSup (.gaussian M) f n j)
      (D * sqrt ((a + 1 / population n) * remainingWeight n j))) (K : ℕ) (hK : k+1 ≤ K) :
    L2Cap (runLaw M.toSamplerData n) (E.indicator (lateGap (.gaussian M) f n j K))
      (bandConstant C A B D * u) := by
  let S := RefreshSchedule.gaussian M
  have hp : 0 < remainingWeight n j := Real.exp_pos _
  have hN : 0 < population n := by unfold population; positivity
  have he : 2*u ≤ r 1 := by linarith
  have hbk : a ≤ b * remainingWeight n k := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hk.le hb0.le)
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,hb]
    nlinarith only [hs,mul_le_mul_of_nonneg_left ha' hp.le,sq_nonneg u]
  have hz : Region S n (k+1) k 0 u E := by
    refine ⟨fun ω hω => (hstop ω hω).trans he,?_,hstop⟩
    intro ω _ i _
    refine ⟨(S.currentMass_bounds n ω i).1,?_⟩
    have hz' (x) : rankMark M 0 x = 0 :=
      ite_eq_right (show 0 ≤ M.mass x from ENNReal.toReal_nonneg).not_gt
    simp [RefreshSchedule.liveMean,hz',hu.le]
  have hm' := h.band_middle_cost ht hc (by positivity) (by positivity) hb0 hb' ha hj hbk
    hstart hm hf bf hf'
  have hl := h.tail_cost ht (by positivity) hu he hk' hz hf bf K
  apply (variation bf (hjk.trans (Nat.le_succ _)) hK hm' hl hnoise).weaken
  exact band_cost_scale (sqrt_pos.mpr hN) (sq_sqrt hN.le) hB h.walk.pos.le hD hu
    (hu'.le.trans (weight_one n j)) hp (weight_one n j) hw hs hb ha' hn

end ParticleReview.Shrinking.Small
