module

public import ParticleModerateLaw
import ProjectionVariance

/-! # The degenerate case and polynomial moderate scales -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Moderate

theorem Scale.power {a : ℝ} (ha : 0 < a) (hu : a < 1/2) :
    Scale (fun n => population n ^ a) := by
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨(tendsto_rpow_atTop ha).comp hn,?_⟩
  apply (((tendsto_rpow_atTop (sub_pos.mpr hu)).comp hn).const_div_atTop 1).congr
  intro n
  have hp : 0 < population n := by unfold population; positivity
  simp only [Function.comp_apply,rpow_sub hp,← sqrt_eq_rpow]
  rw [one_div,inv_div]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, Ω n → ℝ} {h : ℕ → ℝ} {V : ℝ}

theorem QuadraticMGF.zero (hm : QuadraticMGF μ h X 0) (hh : Scale h) : Small μ h X := by
  intro x hx L hL
  let θ := (L+2)/x
  have ht : 0 < θ := by unfold θ; positivity
  have he : θ*x = L+2 := div_mul_cancel₀ _ hx.ne'
  filter_upwards [hh.pos,hm θ 1 one_pos,hm (-θ) 1 one_pos,
    hh.absorb (show 1 < θ*x-L by linarith) 2] with n hn ha hb hg
  apply (mul_le_mul_iff_right₀ (exp_pos (θ*x*h n^2))).mp
  apply (tilt_tail hn ht x ha.1 hb.1).trans
  apply (add_le_add ha.2.2 hb.2.2).trans
  simp only [mul_zero,zero_div,zero_add,← two_mul,← exp_add,← add_mul,← sub_eq_add_neg]
  exact hg

theorem MDP.not_small (hm : MDP μ h X V) (hh : Scale h) : ¬ Small μ h X := by
  intro hs
  let r := 2^2/(2*V)+1
  have hr : 0 < r := by have hv := hm.pos; unfold r; positivity
  obtain ⟨n,hn,hl,hu⟩ := (hh.pos.and ((hm.lower 2 1 one_pos r (lt_add_one _)).and
    (hs 1 one_pos (r+1) (by positivity)))).exists
  have hd : {ω | |X n ω - 2*h n| < 1*h n} ⊆ {ω | 1*h n ≤ |X n ω|} := by
    intro ω hω
    have h' := (abs_lt.mp (show |X n ω - 2*h n| < 1*h n from hω)).1
    exact le_trans (by linarith : 1*h n ≤ X n ω) (le_abs_self _)
  have he := exp_le_exp.mp (hl.trans ((measureReal_mono hd).trans hu))
  linarith [sq_pos_of_pos hn]

theorem record_small_iff {d : ℕ} (M : Model d) (hh : Scale h) {t : ℝ} (ht : 0 ≤ t)
    (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Small (runLaw M.toSamplerData) h (fun n ω => centeredRecord M n ω t f) ↔
      xiCov M t f t f = 0 := by
  constructor
  · intro hs
    exact le_antisymm (le_of_not_gt fun hv =>
      (record_mdp M hh ht f hf bf hv).not_small hh hs) (xiCov_self_nonneg M ht hf bf)
  · intro he
    have hm := (backward_mgf M hh ht f hf bf).2
    rw [he] at hm
    simpa only [sub_add_cancel] using Small.add
      (record_equivalent M hh ht hf bf.choose_spec) hh (hm.zero hh)

end ParticleReview.Moderate
