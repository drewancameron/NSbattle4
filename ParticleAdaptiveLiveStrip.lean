module

public import ParticleAdaptiveClockComparison
public import ParticleAdaptiveInitialMass

/-! # G5.35 for the current adaptive grid maximum

Use the mass comparison on one fixed interval. The strict unit record
starts at zero, so its modulus controls the incoming part of the clock. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Filter Real
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

theorem scaledCurrentCutoffGrid_incoming_lpNorm (κ : ℝ) {c C : ℝ} (hc : 0 < c)
    (hcC : c ≤ C) (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      lpNorm (S.scaledCurrentCutoffGrid n δ) 2 (runLaw M.toSamplerData n) ≤ ε := by
  let f := fun _ : Point d => (1:ℝ)
  have hf : Measurable f := measurable_const
  have hb (x) : |f x| ≤ 1 := abs_one.le
  obtain ⟨η,hη,hmod⟩ := (eventually_mem_nhdsWithin.and
    (S.unit_movingCut_timeModulus_lpNorm κ hc hcC hS (H := 1) zero_le_one hf hb (half_pos hε))).exists
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη zero_lt_one)] with δ hd
  obtain ⟨hA,hi,hl⟩ := S.massComparison κ hc hcC hS
    (H := 1) zero_le_one .current
  filter_upwards [hmod,hl.eventually_lt_const (half_pos hε)] with n hn ha
  let A := supError 1 (fun ω t => S.massResidual .current n ω t)
  let V := S.movingCutRecord (H := 1) n f
  let Z := fun ω => timeModulus (V ω) η
  let t₀ : ClockInterval 1 := ⟨0,le_rfl,zero_le_one⟩
  have hbound (ω) : ‖S.scaledCurrentCutoffGrid n δ ω‖ ≤ (A + Z) ω := by
    rw [norm_of_nonneg (S.scaledCurrentCutoffGrid_nonneg n δ ω)]
    apply (S.scaledCurrentCutoffGrid_le_sup n hd.1.le ω).trans
    let : Nonempty (ClockInterval δ) := ⟨⟨0,le_rfl,hd.1.le⟩⟩
    apply ciSup_le
    intro t
    let s : ClockInterval 1 := ⟨t,t.2.1,t.2.2.trans (lt_min_iff.mp hd.2).2.le⟩
    have he (u : ClockInterval 1) : V ω u = S.unitCutValue n ω u := rfl
    have hst : dist s t₀ < η := by
      change |(t:ℝ)-0| < η
      rw [sub_zero,abs_of_nonneg t.2.1]
      exact t.2.2.trans_lt (lt_min_iff.mp hd.2).1
    have hX : |S.unitCutValue n ω s| ≤ Z ω := by
      have hz : V ω t₀ = 0 := (he t₀).trans (S.unitCutValue_zero n ω)
      rw [← he,← sub_zero (V ω s),← hz,← Real.dist_eq]
      exact dist_le_timeModulus (f := V ω)
        ⟨_,fun u => S.movingCutRecord_bound n hf hb ω u (r u)⟩ hst
    have hterm : |r s * S.unitCutValue n ω s| ≤ Z ω := by
      rw [abs_mul,abs_of_pos (show 0 < r s from exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr s.2.1))).trans hX
    have hsum : |S.scaledMass .current n ω s + r s * S.unitCutValue n ω s| ≤
        A ω := le_ciSup (hA n ω) s
    rw [← abs_of_nonneg (sqrt_nonneg _),← abs_mul]
    change |S.scaledMass .current n ω s| ≤ A ω + Z ω
    simpa only [add_sub_cancel_right] using (abs_sub ..).trans (add_le_add hsum hterm)
  exact (lpNorm_mono_real ((hi n).add hn.1) hbound).trans
    ((lpNorm_add_le (hi n) (by norm_num)).trans ((add_le_add ha.le hn.2).trans_eq (add_halves ε)))

end ParticleReview.AdaptiveRule
