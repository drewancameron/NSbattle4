module

public import ParticleBandDriftSplit
import RefreshGaussianRows
import StoppingMeasurability
import ParticleLateTransferChar
import ParticleLateLive

/-! # Mean absolute error of the frozen predictor on a fixed prefix -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
open Peak
variable {d : ℕ} {M : Model d} {m : Point d} {a : ℕ → ℝ}

theorem Peak.live_integrable (M : Model d) {f : Point d → ℝ} (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ 1) (n i : ℕ) (b : ℝ) :
    Integrable (fun ω => |(RefreshSchedule.gaussian M).liveMean n ω i f - b|)
      (runLaw M.toSamplerData n) := by
  have h : Measurable (fun ω => (RefreshSchedule.gaussian M).liveMean n ω i f) := by
    simp only [RefreshSchedule.gaussian_liveMean]
    exact measurable_liveMean _ _ _ hf
  have hi : Integrable (fun ω => (RefreshSchedule.gaussian M).liveMean n ω i f)
      (runLaw M.toSamplerData n) := .of_bound h.aestronglyMeasurable 1
        (ae_of_all _ fun ω => abs_liveMean (.gaussian M) bf n ω i)
  exact (hi.sub (integrable_const b)).abs

private theorem broad_error (M : Model d) (J : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n i, i ≤ completed n J →
      ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
        (∫ ω, |(RefreshSchedule.gaussian M).liveMean n ω i f -
          (∫ x, cutTest M (remainingWeight n i) f x ∂M.prior) / remainingWeight n i|
            ∂runLaw M.toSamplerData n) ≤ B / sqrt (population n) := by
  obtain ⟨A,hA,ht⟩ := gaussian_total_control M
  refine ⟨exp J*(A+A),by positivity,?_⟩
  intro n i hi f hf bf
  obtain ⟨U,hU,hb,hu⟩ := TotalControl.live (ht n) hf bf i
  have hv : 0 < remainingWeight n i := exp_pos _
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (((hU.integrable (by norm_num)).norm).const_mul (exp J)) ?_).trans
  · rw [integral_const_mul,mul_div_assoc,add_div]
    exact mul_le_mul_of_nonneg_left ((late_integral_norm_le hU).trans hb) (exp_pos _).le
  refine ae_of_all _ fun ω => ?_
  rw [← inv_mul_le_iff₀ (exp_pos _),← exp_neg]
  apply (mul_le_mul_of_nonneg_right (prefix_volume n hi) (abs_nonneg _)).trans
  rw [← abs_of_pos hv,← abs_mul,abs_of_pos hv,mul_sub,mul_div_cancel₀ _ hv.ne']
  exact (hu ω).trans (le_abs_self _)

theorem band_frozen_error (hm : M.V m = 0) (J : ℕ) (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i ≤ completed n J,
      (∫ ω, |bandFrozen M (a n) n ω i - a n / remainingWeight n i -
        rareHolding M (i / population n) m * ((RefreshSchedule.gaussian M).liveMean n ω i
          (rankMark M (a n)) - a n / remainingWeight n i)| ∂runLaw M.toSamplerData n) ≤
        ε*B*sqrt (a n / population n) := by
  obtain ⟨C,hC,hc⟩ := centered_split M
  obtain ⟨P,hP,hp⟩ := live_mark M J ha hs
  obtain ⟨A,hA,hb⟩ := broad_error M J
  refine ⟨P+C*A,by positivity,?_⟩
  intro ε he
  obtain ⟨b,hb',hh⟩ := mesh_holding_uniform hm J he
  filter_upwards [hp,large_cut hs,ha.eventually_lt_const hb',
    ha.eventually_lt_const (exp_pos (-(J:ℝ))),ha.sqrt.eventually_lt_const
      (show sqrt 0 < ε by rwa [sqrt_zero])] with n h hn ht hv hu
  intro i hi
  have hN : 0 < population n := by unfold population; positivity
  have ht' : (i:ℝ)/population n ∈ Icc (0:ℝ) J := ⟨by positivity,(div_le_iff₀' hN).mpr
    ((Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity)))⟩
  have ha' := hn.1
  obtain ⟨H,D,hH,bH,sH,hD,bD,hx⟩ := hc (m := m) ha' (hv.le.trans (prefix_volume n hi)) he
    (fun x hx => hh _ ht' x (hx.trans ht))
  let v := remainingWeight n i
  let z := ∫ x, H x ∂M.prior
  let w := ∫ x, cutTest M v D x ∂M.prior
  have ii := (live_integrable M hH bH n i (z/v)).const_mul ε
  have ij := (live_integrable M hD bD n i (w/v)).const_mul (C*a n)
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (ii.add ij) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add ii ij,integral_const_mul,integral_const_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left (h i hi hH bH sH) he.le)
      (mul_le_mul_of_nonneg_left (hb n i hi hD bD) (mul_pos hC ha').le)).trans
    rw [mul_add,add_mul,mul_assoc ε P]
    apply add_le_add le_rfl
    rw [sqrt_div ha'.le]
    have hle : a n ≤ ε*sqrt (a n) := (mul_self_sqrt ha'.le).ge.trans
      (mul_le_mul_of_nonneg_right hu.le (sqrt_nonneg _))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC.le)
      (div_nonneg hA (sqrt_nonneg (population n)))).trans_eq (by ring)
  refine ae_of_all _ fun ω => ?_
  have hh' := hx ω
  dsimp only [Pi.add_apply] at hh' ⊢
  rw [hh']
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos he,abs_mul,abs_of_pos (mul_pos hC ha')]

end ParticleReview.Shrinking
