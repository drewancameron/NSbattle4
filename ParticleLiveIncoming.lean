module

public import ParticleScheduledClock
public import ParticleLiveRegularity

/-! # G5.35 for the current scheduled grid maximum

Use the mass comparison on one fixed interval. The strict unit record
starts at zero, so its modulus controls the incoming part of the clock. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d m l : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem scaledCurrentCutoffGrid_incoming_lpNorm (hrev : S.Reversible)
    (F : RefreshTests M S.moves m l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      lpNorm (S.scaledCurrentCutoffGrid n δ) 2 (runLaw M.toSamplerData n) ≤ ε := by
  let f := fun _ : Point d => (1:ℝ)
  have hf : Measurable f := measurable_const
  have hb (x) : |f x| ≤ 1 := abs_one.le
  obtain ⟨η,hη,hmod⟩ := (eventually_mem_nhdsWithin.and
    (S.movingCut_timeModulus_lpNorm hrev (H := 1) zero_le_one hf hb (half_pos hε))).exists
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη zero_lt_one)] with δ hd
  obtain ⟨hA,hi,hl⟩ := ParticleReview.scheduled_mass_comparison S hrev F
    (H := 1) zero_le_one .current
  filter_upwards [hmod,hl.eventually_lt_const (half_pos hε)] with n hn ha
  let A := supError 1 (fun ω t => S.fluctuation F n ω t .current +
    r t * S.fluctuation F n ω t (.cut F.oneIndex))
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
    have he (u : ClockInterval 1) : V ω u = S.fluctuation F n ω u (.cut F.oneIndex) := by
      simp only [V,movingCutRecord,centeredRecord,fluidRecordMean_cutTest,
        fluctuation,observation,centre,F.one_eq,f]
    have hst : dist s t₀ < η := by
      change |(t:ℝ)-0| < η
      rw [sub_zero,abs_of_nonneg t.2.1]
      exact t.2.2.trans_lt (lt_min_iff.mp hd.2).1
    have hX : |S.fluctuation F n ω s (.cut F.oneIndex)| ≤ Z ω := by
      have hz : V ω t₀ = 0 := (he t₀).trans (S.fluctuation_cut_one_zero F n ω)
      rw [← he,← sub_zero (V ω s),← hz,← Real.dist_eq]
      exact dist_le_timeModulus (f := V ω)
        ⟨_,fun u => S.movingCutRecord_bound n hf hb ω u (r u)⟩ hst
    have hterm : |r s * S.fluctuation F n ω s (.cut F.oneIndex)| ≤ Z ω := by
      rw [abs_mul,abs_of_pos (show 0 < r s from exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr s.2.1))).trans hX
    have hsum : |S.fluctuation F n ω s .current + r s * S.fluctuation F n ω s (.cut F.oneIndex)| ≤
        A ω := le_ciSup (hA n ω) s
    rw [← abs_of_nonneg (sqrt_nonneg _),← abs_mul]
    change |S.fluctuation F n ω s .current| ≤ A ω + Z ω
    simpa only [add_sub_cancel_right] using (abs_sub ..).trans (add_le_add hsum hterm)
  exact (lpNorm_mono_real ((hi n).add hn.1) hbound).trans
    ((lpNorm_add_le (hi n) (by norm_num)).trans ((add_le_add ha.le hn.2).trans_eq (add_halves ε)))

end NestedSampling.RefreshSchedule
