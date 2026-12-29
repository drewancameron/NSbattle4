module

public import ParticleMatrixVariance
public import ParticleMatrixMinorization
public import ParticleMatrixRejection
public import ParticleMatrixAccepted

/-! # A matrix criterion for logarithmic clock variance

Choose one pair of constants for the entire spectral band, before
choosing the covariance curve, terminal level or attempt count.
See `matrixScaleBounds_attempts` for the change in T.
The scalar comparison only needs the quadratic inequalities at late
times. The curve may be Borel, even on the initial time interval. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter NestedSampling
open scoped Topology MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d) {c C δ ε s b : ℝ}
    {B : ℝ → Matrix (Fin d) (Fin d) ℝ}

def MatrixScaleBounds (c C δ ε : ℝ) : Prop :=
  δ ∈ Ioo (0:ℝ) 1 ∧ ε ∈ Ioo (0:ℝ) 1 ∧ δ ≤ 1-ε ∧
  ∀ᶠ s : ℝ in atTop, ∀ A : Matrix (Fin d) (Fin d) ℝ,
    (Real.exp (-2*s/d)*c) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A →
    A ≤ (Real.exp (-2*s/d)*C) • (1 : Matrix (Fin d) (Fin d) ℝ) →
    ScaleMinorizes M s (randomWalkKernel M (multivariateGaussian 0 A)) ε ∧
    ∀ x, M.mass x < r s →
      δ ≤ 1 - ∫ z, massAcceptance M (r s) x (x+z) ∂multivariateGaussian 0 A

theorem matrixScaleBounds_exists (hc : 0 < c) (hcC : c ≤ C) :
    ∃ δ ε, MatrixScaleBounds M c C δ ε := by
  obtain ⟨δ,hδ,hd⟩ := matrixRejects M hc
  obtain ⟨ε,he,hu⟩ := matrixMinorizes M hc hcC
  refine ⟨min δ (1-ε),ε,⟨lt_min hδ.1 (sub_pos.mpr he.2),
    lt_of_le_of_lt (min_le_left _ _) hδ.2⟩,he,min_le_right _ _,?_⟩
  filter_upwards [hd,hu] with s hs h A hl hh
  exact ⟨h A hl hh,fun x hx => (min_le_left _ _).trans (hs A hl x hx)⟩

theorem matrixGaussian_lower (hB : Measurable B) (hp : (B s).PosDef)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hδ : 0 ≤ δ)
    (hr : ∀ x, M.mass x < r s →
      δ ≤ 1 - ∫ z, massAcceptance M (r s) x (x+z) ∂multivariateGaussian 0 (B s)) :
    let S u := gaussianSchedule M (B u)
    δ^M.T * scaleVar S b s ≤ scalePair S b s := by
  intro S
  have hK : (randomWalkKernel M (multivariateGaussian 0 (B s))).IsReversible M.prior :=
    gaussianSchedule_reversible M (B s) ⟨0,M.T_pos⟩
  exact scalePair_lower S (gaussianSchedule_measurable M hB)
    (fun _ => gaussianSchedule_reversible M _) hs hsb _ hK (gaussianSchedule_moves M _) hδ
    (randomWalkStep_lower M s _ hr (matrixAccepted_nonneg M _ hp s))

theorem matrixGaussian_upper (hB : Measurable B) (hs : 0 ≤ s) (hsb : s ≤ b) (he : ε < 1)
    (h : ScaleMinorizes M s (randomWalkKernel M (multivariateGaussian 0 (B s))) ε) :
    let S u := gaussianSchedule M (B u)
    |scalePair S b s| ≤ (1-ε)^M.T * scaleVar S b s := by
  intro S
  apply scalePair_bound S (gaussianSchedule_measurable M hB)
    (fun _ => gaussianSchedule_reversible M _) hs hsb he
  rw [show (S s).moves = _ from gaussianSchedule_moves M (B s)]
  intro R hR
  rw [(List.mem_replicate.mp hR).2]
  exact h

/-- Every curve in the band has the stated penalty for any fixed T
satisfying the upper contraction test. No rate is claimed in the gap. -/
theorem matrixGaussian_growth (hc : 0 < c) (hB : Measurable B) (hb : MatrixScaleBand B c C)
    (h : MatrixScaleBounds M c C δ ε) (hmix : (1-ε)^M.T < 1/2) :
    1 < 1/(1-2*δ^M.T) ∧
    1/(1-2*δ^M.T) ≤ liminf (fun b => matrixGaussianVariance M B b / b) atTop ∧
    liminf (fun b => matrixGaussianVariance M B b / b) atTop ≤
      limsup (fun b => matrixGaussianVariance M B b / b) atTop ∧
    limsup (fun b => matrixGaussianVariance M B b / b) atTop ≤ 1/(1-2*(1-ε)^M.T) := by
  obtain ⟨hd,hε,hle,he⟩ := h
  obtain ⟨t,ht⟩ := eventually_atTop.1 ((he.and hb).and (eventually_ge_atTop (0:ℝ)))
  apply scaleGrowth (ht t le_rfl).2 (pow_pos hd.1 M.T) (pow_le_pow_left₀ hd.1.le hle M.T) hmix
  intro b hbt
  refine ⟨_,_,scaleClock_equation _ (gaussianSchedule_measurable M hB)
    (fun _ => gaussianSchedule_reversible M _) ((ht t le_rfl).2.trans hbt),rfl,?_⟩
  intro s hs
  obtain ⟨⟨hstep,hl,hu⟩,hs₀⟩ := ht s hs.1
  obtain ⟨hm,hr⟩ := hstep (B s) hl hu
  exact ⟨matrixGaussian_lower M hB (posDef_of_scalar_lower (mul_pos (Real.exp_pos _) hc) hl)
    hs₀ hs.2 hd.1.le hr,le_trans (le_abs_self _) (matrixGaussian_upper M hB hs₀ hs.2 hε.2 hm)⟩

/-- At fixed T a large lower scale forces at least exponential growth.
This direction imposes no upper spectral bound. -/
theorem matrixGaussian_large :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ c : ℝ in atTop, ∀ B : ℝ → Matrix (Fin d) (Fin d) ℝ,
      Measurable B → (∀ᶠ s : ℝ in atTop,
        (Real.exp (-2*s/d)*c) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B s) →
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ b : ℝ in atTop, D * Real.exp (γ*b) ≤ matrixGaussianVariance M B b := by
  have hp : Continuous (fun δ : ℝ => δ^M.T) := by fun_prop
  have he : ∀ᶠ δ : ℝ in 𝓝[<] (1:ℝ), 1/2 < δ^M.T :=
    (hp.continuousWithinAt (x := 1) (s := Iio 1)).eventually
      (lt_mem_nhds (show 1/2 < (1:ℝ)^M.T by simp; norm_num))
  have hm : ∀ᶠ δ : ℝ in 𝓝[<] 1, δ ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨δ,hδ,hpow⟩ := (hm.and he).exists
  refine ⟨2*δ^M.T-1,by linarith,?_⟩
  filter_upwards [matrixRejects_large M hδ,eventually_gt_atTop 0] with c h hc B hB hl
  obtain ⟨t,ht⟩ := eventually_atTop.1 ((h.and hl).and (eventually_ge_atTop (0:ℝ)))
  apply scaleExponentialGrowth (ht t le_rfl).2 hpow
  intro b hb
  refine ⟨_,_,scaleClock_equation _ (gaussianSchedule_measurable M hB)
    (fun _ => gaussianSchedule_reversible M _) ((ht t le_rfl).2.trans hb),rfl,?_⟩
  intro s hs
  obtain ⟨⟨hstep,hlo⟩,hs₀⟩ := ht s hs.1
  exact matrixGaussian_lower M hB (posDef_of_scalar_lower (mul_pos (Real.exp_pos _) hc) hlo)
    hs₀ hs.2 hδ.1.le (hstep (B s) hlo)

end ParticleReview
