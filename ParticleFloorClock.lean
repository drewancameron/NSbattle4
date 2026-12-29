module

public import ParticleFloorLog
public import ParticleFloorInputs
public import ParticleAdaptiveRawCutoffs
public import ParticleAdaptivePhysicalMoments
import all ParticleAdaptivePhysicalMoments
import all ParticleAdaptiveTaylor
import ClockTaylorBound

/-! # From raw mass moments to uniform clock moments

Below half the terminal fluid mass, the squared scaled cutoff error pays
for a factor of the population. This cancels the linear loss in the
unrestricted Gaussian terminal bound. The usual logarithmic Taylor
estimate then applies to both physical conventions. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real
namespace ParticleReview
variable {d : ℕ} (M : Model d) (κ : ℝ) {H : ℝ}

open AdaptiveRule

theorem raw_terminal_moments (hH : 0 ≤ H) (hcut : (rawRule M κ).CutoffMoments H)
    (p : ℕ) (hp : 0 < p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n,
      let Y := fun ω => -log ((rawRule M κ).currentMass n ω (completed n H))
      MemLp Y p (runLaw M.toSamplerData n) ∧ lpNorm Y p (runLaw M.toSamplerData n) ≤ D := by
  let S := rawRule M κ
  let q := 3*p
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨C,hC,hc⟩ := gaussian_terminal_moment M hH q hq
  obtain ⟨B,hB,hb⟩ := hcut q hq
  let ρ := r H / 2
  have hr : 0 < ρ := half_pos (exp_pos _)
  have hρ : 0 ≤ -log ρ := neg_nonneg.mpr (log_nonpos hr.le
    (by unfold ρ; linarith [show r H ≤ 1 from exp_le_one_iff.mpr (neg_nonpos.mpr hH)]))
  refine ⟨-log ρ + (ρ^2)⁻¹ * (C+B)^3,by positivity,fun n => ?_⟩
  intro Y
  let μ := runLaw M.toSamplerData n
  let N := population n
  have hN : 0 < N := by unfold N population; positivity
  let U := S.scaledCurrentCutoffSup n H
  let F := N⁻¹ • Y + U
  have hY : MemLp Y q μ ∧ lpNorm Y q μ ≤ C * N :=
    hc (fun n _ => rawFit κ n) (fun n _ => measurable_rawFit κ n) n
  have hU : MemLp U q μ ∧ lpNorm U q μ ≤ B := hb n
  have hy (ω) : 0 ≤ Y ω := by
    obtain ⟨h₀,h₁⟩ := S.currentMass_bounds n ω (completed n H)
    exact neg_nonneg.mpr (log_nonpos h₀ h₁)
  have hu (ω) : 0 ≤ U ω := Real.iSup_nonneg fun _ => mul_nonneg (sqrt_nonneg _) (abs_nonneg _)
  have hf (ω) : 0 ≤ F ω := add_nonneg (mul_nonneg (by positivity) (hy ω)) (hu ω)
  have hl : lpNorm F q μ ≤ C+B := by
    apply (lpNorm_add_le (hY.1.const_smul N⁻¹)
      (by exact_mod_cast hq : (1:ENNReal) ≤ q)).trans
    refine add_le_add ?_ hU.2
    rw [lpNorm_const_smul, Real.nnnorm_of_nonneg (inv_nonneg.mpr hN.le)]
    exact (mul_le_mul_of_nonneg_left hY.2 (inv_nonneg.mpr hN.le)).trans_eq (by field_simp)
  obtain ⟨hm,hm'⟩ := cube_moment hf ((hY.1.const_smul N⁻¹).add hU.1) hl
  let W := (fun _ => -log ρ) + (ρ^2)⁻¹ • (fun ω => F ω ^ 3)
  have h₁ : MemLp (fun _ => -log ρ) p μ := memLp_const _
  have hW : MemLp W p μ := h₁.add (hm.const_smul _)
  have hd (ω) : ‖Y ω‖ ≤ W ω := by
    rw [Real.norm_of_nonneg (hy ω)]
    change Y ω ≤ -log ρ + (ρ^2)⁻¹ * F ω ^ 3
    let x := S.currentMass n ω (completed n H)
    by_cases h : ρ ≤ x
    · exact (neg_le_neg (log_le_log hr h)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (pow_nonneg (hf ω) _)))
    have hh : sqrt N * ρ ≤ U ω :=
      (mul_le_mul_of_nonneg_left (by
        change ρ ≤ |x-r H|
        apply le_trans _ (neg_le_abs _)
        unfold ρ at *
        linarith) (sqrt_nonneg N)).trans (S.le_scaledCurrentCutoffSup n ω
          (show H ∈ Icc 0 H from ⟨hH,le_rfl⟩))
    apply le_add_of_nonneg_of_le hρ
    rw [le_inv_mul_iff₀ (by positivity : 0 < ρ^2)]
    calc
      _ = (N⁻¹ * Y ω) * (sqrt N * ρ)^2 := by rw [mul_pow,sq_sqrt hN.le]; field_simp
      _ ≤ F ω * (F ω)^2 := by
        have hv : 0 ≤ N⁻¹ * Y ω := mul_nonneg (by positivity) (hy ω)
        exact mul_le_mul (le_add_of_nonneg_right (hu ω))
          (pow_le_pow_left₀ (by positivity) (hh.trans (le_add_of_nonneg_left hv)) 2)
          (sq_nonneg _) (hf ω)
      _ = _ := by ring
  refine ⟨hW.mono' hY.1.aestronglyMeasurable (ae_of_all _ hd),(lpNorm_mono_real hW hd).trans ?_⟩
  apply (lpNorm_add_le h₁ (by exact_mod_cast hp : (1:ENNReal) ≤ p)).trans
  rw [lpNorm_const_smul,Real.nnnorm_of_nonneg (show 0 ≤ (ρ^2)⁻¹ by positivity)]
  exact add_le_add (by simp [hp.ne',abs_of_nonpos (neg_nonneg.mp hρ)])
    (mul_le_mul_of_nonneg_left hm' (by positivity))

variable (hH : 0 ≤ H) (hcut : (rawRule M κ).CutoffMoments H)
include hH hcut

private theorem raw_taylor_bound (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp ((rawRule M κ).clockTaylorBound n H) p (runLaw M.toSamplerData n) ∧
      lpNorm ((rawRule M κ).clockTaylorBound n H) p (runLaw M.toSamplerData n) ≤
        C / sqrt (population n) := by
  let S := rawRule M κ
  let q := 3*p
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : 1 ≤ (q : ENNReal) := by exact_mod_cast hq
  obtain ⟨B,hB,hb⟩ := hcut q hq
  obtain ⟨A,hA,ha⟩ := raw_terminal_moments M κ hH hcut q hq
  let D := 1 + A + (B + 1)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D^3 / (r H/2)^2, div_nonneg (by positivity) (sq_nonneg _), fun n => ?_⟩
  obtain ⟨hm,hy⟩ := ha n
  obtain ⟨hc,ht⟩ := hb n
  have h₁ : MemLp (fun _ => (1:ℝ)) q (runLaw M.toSamplerData n) := memLp_const _
  let F := (fun _ => (1 : ℝ)) + (fun ω => -log (S.currentMass n ω (completed n H))) +
    (S.scaledCurrentCutoffSup n H + fun _ => 1)
  have hn (ω) : 0 ≤ F ω := by
    obtain ⟨h₀,h₁⟩ := S.currentMass_bounds n ω (completed n H)
    have hy := neg_nonneg.mpr (log_nonpos h₀ h₁)
    have hc : 0 ≤ S.scaledCurrentCutoffSup n H ω :=
      Real.iSup_nonneg fun _ => mul_nonneg (sqrt_nonneg _) (abs_nonneg _)
    dsimp [F]
    positivity
  have hF : lpNorm F q (runLaw M.toSamplerData n) ≤ D := by
    apply (lpNorm_add_le (h₁.add hm) hq').trans
    apply add_le_add
    · apply (lpNorm_add_le h₁ hq').trans
      exact add_le_add (by simp [hq.ne']) hy
    · apply (lpNorm_add_le hc hq').trans
      exact add_le_add ht (by simp [hq.ne'])
  obtain ⟨h₃,hh⟩ := cube_moment hn ((h₁.add hm).add (hc.add h₁)) hF
  let c := 1 / ((r H/2)^2 * sqrt (population n))
  have hcn : 0 ≤ c := div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (sqrt_nonneg _))
  refine ⟨h₃.const_smul c, ?_⟩
  change lpNorm (c • (fun ω => F ω ^ 3)) p (runLaw M.toSamplerData n) ≤ _
  rw [lpNorm_const_smul, Real.nnnorm_of_nonneg hcn]
  exact (mul_le_mul_of_nonneg_left hh hcn).trans_eq (by unfold c; ring)

theorem raw_scaledMass_moments (h : CutoffKind) (p : ℕ) (hp : 0 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      MemLp (supError H ((rawRule M κ).scaledMass h n)) p (runLaw M.toSamplerData n) ∧
      lpNorm (supError H ((rawRule M κ).scaledMass h n)) p (runLaw M.toSamplerData n) ≤ B := by
  let S := rawRule M κ
  obtain ⟨B,hB,hb⟩ := hcut p hp
  refine ⟨B+1,by positivity,fun n => ?_⟩
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let U := S.scaledCurrentCutoffSup n H + (fun _ => 1)
  have hU : MemLp U p (runLaw M.toSamplerData n) := (hb n).1.add (memLp_const _)
  have hdom (ω) : ‖supError H (S.scaledMass h n) ω‖ ≤ U ω := by
    unfold supError
    rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)]
    apply ciSup_le
    intro t
    rw [scaledMass,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact S.scaled_physicalMass_sub_r_le n ω t.2 (S.cutoff_cases h n ω t)
  refine ⟨hU.mono' (S.scaledMass_sup h n hH).1.aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real hU hdom).trans ?_⟩
  apply (lpNorm_add_le (hb n).1 (by exact_mod_cast hp : 1 ≤ (p : ENNReal))).trans
  exact add_le_add (hb n).2 (by simp [hp.ne'])

theorem raw_scaledLogClock_moments (h : CutoffKind) (p : ℕ) (hp : 0 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      MemLp (supError H ((rawRule M κ).scaledLogClock h n)) p (runLaw M.toSamplerData n) ∧
      lpNorm (supError H ((rawRule M κ).scaledLogClock h n)) p (runLaw M.toSamplerData n) ≤ B := by
  let S := rawRule M κ
  obtain ⟨A,hA,ha⟩ := raw_taylor_bound M κ hH hcut p hp
  obtain ⟨B,hB,hb⟩ := raw_scaledMass_moments M κ hH hcut h p hp
  refine ⟨A + exp H * B,by positivity,fun n => ?_⟩
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let μ := runLaw M.toSamplerData n
  let U := supError H (S.scaledMass h n)
  let V := supError H (S.scaledLogClock h n)
  let W := S.clockTaylorBound n H + exp H • U
  have hW : MemLp W p μ := (ha n).1.add ((hb n).1.const_smul _)
  have hdom : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ W ω := by
    filter_upwards [rawRule_positiveCutoffs M κ n] with ω hω
    have hpos := (hω (completed n H)).1
    unfold V supError
    rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)]
    apply ciSup_le
    intro t
    have ht : |S.logTaylorError h n ω t| ≤ S.clockTaylorBound n H ω :=
      by
        have hq := S.cutoff_cases h n ω t
        have hl := S.terminal_currentMass_le n ω t.2 hq
        have hy := neg_nonneg.mpr (log_nonpos hpos.le (S.currentMass_bounds n ω (completed n H)).2)
        have he := scaled_clock_taylor_le t.2 (by unfold population; positivity : 0 < population n)
          (hpos.trans_le hl) hy (neg_le_neg (log_le_log hpos hl))
          (S.scaled_physicalMass_sub_r_le n ω t.2 hq)
        exact he.trans_eq (by rw [clockTaylorBound,one_div,div_eq_mul_inv,mul_comm])
    have hm : |S.scaledMass h n ω t| ≤ U ω := (S.scaledMass_sup h n hH).2 ω t t.2
    have he : S.scaledLogClock h n ω t =
        S.logTaylorError h n ω t - exp t * S.scaledMass h n ω t := by
      rw [logTaylorError,r,exp_neg,div_inv_eq_mul,mul_comm (exp _),add_sub_cancel_right]
    rw [he]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact add_le_add ht (mul_le_mul (exp_le_exp.mpr t.2.2) hm (abs_nonneg _) (exp_pos _).le)
  have hm : AEStronglyMeasurable V μ := (S.scaledLogClock_sup h n hH).1.aestronglyMeasurable
  refine ⟨hW.mono' hm hdom, ?_⟩
  calc
    lpNorm V p μ ≤ lpNorm W p μ :=
      ENNReal.toReal_mono hW.eLpNorm_ne_top (eLpNorm_mono_ae_real hm hdom)
    _ ≤ lpNorm (S.clockTaylorBound n H) p μ + lpNorm (exp H • U) p μ :=
      lpNorm_add_le (ha n).1 (by exact_mod_cast hp : 1 ≤ (p : ENNReal))
    _ ≤ _ := by
      rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      have hs : 1 ≤ sqrt (population n) :=
        Real.one_le_sqrt.mpr (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
      exact add_le_add ((ha n).2.trans (div_le_self hA hs))
        (mul_le_mul_of_nonneg_left (hb n).2 (exp_pos _).le)

end ParticleReview
