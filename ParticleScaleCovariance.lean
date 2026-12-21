module

public import ParticleScaleKernel
import all XiCovariance

/-! # Contraction by minorization for a sequence of censored moves

Subtract the constant part of the transition on a square test. The
result is a pointwise form of Jensen's inequality for the residual
kernel. Iterating the integrated inequality needs only cut invariance. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling EvidenceBounds Set
namespace ParticleReview
variable {d : ℕ} {M : Model d} {s ε δ : ℝ}
  {R : Kernel (Point d) (Point d)} [IsMarkovKernel R] {f : Point d → ℝ}

def scaleLaw (M : Model d) (s : ℝ) : Measure (Point d) :=
  ENNReal.ofReal (r s)⁻¹ • M.prior.restrict {x | M.mass x < r s}

theorem integral_scaleLaw (M : Model d) (s : ℝ) (f : Point d → ℝ) :
    ∫ x, f x ∂scaleLaw M s = fluidLiveMean M s f :=
  integral_liveLaw M s f

theorem scaleLaw_probability (M : Model d) (hs : 0 ≤ s) :
    IsProbabilityMeasure (scaleLaw M s) := liveLaw_probability M hs

theorem scaleLaw_ae (M : Model d) (s : ℝ) : ∀ᵐ x ∂scaleLaw M s, M.mass x < r s :=
  (ae_restrict_mem (measurableSet_lt M.measurable_mass
    (measurable_const (a := r s)))).filter_mono (Measure.ae_smul_measure_le _)

theorem scaleIntegrable {μ : Measure (Point d)} [IsFiniteMeasure μ] (hf : BB f) :
    Integrable f μ :=
  .of_bound hf.meas.aestronglyMeasurable _ (ae_of_all _ hf.bound.choose_spec)

theorem scaleStep_bb (M : Model d) (s : ℝ) (R : Kernel (Point d) (Point d)) [IsMarkovKernel R]
    (hf : BB f) : BB (refreshStep M R (r s) f) :=
  ⟨measurable_refreshStep M R _ hf.meas, _, abs_refreshStep_le M R _ hf.bound.choose_spec⟩

theorem scaleProduct_bb (M : Model d) (s : ℝ) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (hf : BB f) :
    BB (refreshProduct M Rs (r s) f) :=
  ⟨measurable_refreshProduct M Rs hRs _ hf.meas, _,
    abs_refreshProduct_le M Rs hRs _ hf.bound.choose_spec⟩

private theorem square_shift {μ : Measure (Point d)} [IsProbabilityMeasure μ] (hf : BB f) (c : ℝ) :
    (∫ x, (f x - c) * (f x - c) ∂μ) =
      (∫ x, f x * f x ∂μ) - 2*c * (∫ x, f x ∂μ) + c*c := by
  have hi : Integrable (fun x => f x * f x - 2*c * f x) μ :=
    (scaleIntegrable (hf.mul hf)).sub ((scaleIntegrable hf).const_mul _)
  simp_rw [show ∀ x, (f x - c) * (f x - c) = f x * f x - 2*c*f x + c*c from fun x => by ring]
  rw [integral_add hi (integrable_const _),
    integral_sub (scaleIntegrable (hf.mul hf)) ((scaleIntegrable hf).const_mul _),
    integral_const_mul, integral_const,probReal_univ,one_smul]

private theorem step_shift (hf : BB f) (c : ℝ) (x : Point d) :
    refreshStep M R (r s) (fun y => (f y - c) * (f y - c)) x =
      refreshStep M R (r s) (fun y => f y * f y) x - 2*c * refreshStep M R (r s) f x + c*c := by
  let g y := if M.mass y < r s then f y else f x
  have hg : BB g := by
    refine ⟨Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
      hf.meas measurable_const, hf.bound.choose, fun y => ?_⟩
    unfold g
    split <;> exact hf.bound.choose_spec _
  have he (a : ℝ → ℝ) (y : Point d) :
      (if M.mass y < r s then a (f y) else a (f x)) = a (g y) := by unfold g; split <;> rfl
  unfold refreshStep
  simp_rw [he (fun z => (z-c)*(z-c)), he (fun z => z*z)]
  exact square_shift (μ := R x) hg c

private theorem bb_shift (hf : BB f) (c : ℝ) : BB (fun y => (f y-c)*(f y-c)) :=
  (hf.sub (.const c)).mul (hf.sub (.const c))

private theorem residual_square (hs : 0 ≤ s) (he : ε < 1) (hr : ScaleMinorizes M s R ε)
    (hf : BB f) (hz : fluidLiveMean M s f = 0) (x : Point d) (hx : M.mass x < r s) :
    refreshStep M R (r s) f x * refreshStep M R (r s) f x ≤
      (1-ε) * (refreshStep M R (r s) (fun y => f y * f y) x -
        ε * fluidLiveMean M s (fun y => f y * f y)) := by
  let := scaleLaw_probability M hs
  let c := refreshStep M R (r s) f x / (1-ε)
  have h := hr _ (bb_shift hf c) (fun _ => mul_self_nonneg _) x hx
  rw [step_shift hf, ← integral_scaleLaw, square_shift hf, integral_scaleLaw,
    integral_scaleLaw, hz] at h
  have hq : 0 < 1-ε := by linarith
  have hc : refreshStep M R (r s) f x = (1-ε)*c := (mul_div_cancel₀ _ hq.ne').symm
  rw [hc] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h hq.le]

theorem scaleStep_contraction (hs : 0 ≤ s) (he : ε < 1) (hr : ScaleMinorizes M s R ε)
    (hrev : R.IsReversible M.prior) (hf : BB f) (hz : fluidLiveMean M s f = 0) :
    let g := refreshStep M R (r s) f
    fluidLiveMean M s (fun x => g x * g x) ≤ (1-ε)^2 * fluidLiveMean M s (fun x => f x * f x) := by
  intro g
  let := scaleLaw_probability M hs
  have hg : BB g := scaleStep_bb M s R hf
  let F := fun y => f y * f y
  have hF : BB F := hf.mul hf
  have hK := scaleStep_bb M s R hF
  let z := ε * fluidLiveMean M s F
  have hi : Integrable (fun x => refreshStep M R (r s) F x - z) (scaleLaw M s) :=
    (scaleIntegrable hK).sub (integrable_const _)
  have h := integral_mono_ae (scaleIntegrable (hg.mul hg)) (hi.const_mul (1-ε))
    ((scaleLaw_ae M s).mono (residual_square hs he hr hf hz))
  have heq : fluidLiveMean M s (refreshStep M R (r s) F) = fluidLiveMean M s F :=
    fluidLiveMean_refreshProduct M [R] (by simp; infer_instance) (by simpa using hrev)
      s hF.meas hF.bound.choose_spec
  rw [integral_const_mul, integral_sub (scaleIntegrable hK) (integrable_const _),
    integral_scaleLaw, integral_scaleLaw, heq, integral_const,probReal_univ,one_smul] at h
  change _ ≤ _ * fluidLiveMean M s F
  unfold z at h
  linarith only [h]

theorem scaleProduct_contraction (hs : 0 ≤ s) (he : ε < 1)
    (Rs : List (Kernel (Point d) (Point d))) (hRs : ∀ R ∈ Rs, IsMarkovKernel R)
    (hrev : ∀ R ∈ Rs, R.IsReversible M.prior)
    (hr : ∀ R ∈ Rs, ScaleMinorizes M s R ε)
    (hf : BB f) (hz : fluidLiveMean M s f = 0) :
    let g := refreshProduct M Rs (r s) f
    fluidLiveMean M s (fun x => g x * g x) ≤
      ((1-ε)^Rs.length)^2 * fluidLiveMean M s (fun x => f x * f x) := by
  induction Rs with
  | nil => simp [refreshProduct]
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    obtain ⟨h₁,hrev⟩ := List.forall_mem_cons.mp hrev
    obtain ⟨h₂,hr⟩ := List.forall_mem_cons.mp hr
    have hg := scaleProduct_bb M s Rs hRs hf
    have heq := (fluidLiveMean_refreshProduct M Rs hRs hrev s hf.meas hf.bound.choose_spec).trans hz
    refine (scaleStep_contraction hs he h₂ h₁ hg heq).trans ?_
    rw [List.length_cons,pow_succ _ Rs.length,mul_pow,mul_comm _ ((1-ε)^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih hRs hrev hr) (sq_nonneg _)

private theorem scale_cross {g : Point d → ℝ} {ρ : ℝ} (hs : 0 ≤ s) (hf : BB f) (hg : BB g)
    (hp : 0 < ρ)
    (h : fluidLiveMean M s (fun x => g x * g x) ≤ ρ^2 * fluidLiveMean M s (fun x => f x * f x)) :
    |fluidLiveMean M s (fun x => f x * g x)| ≤ ρ * fluidLiveMean M s (fun x => f x * f x) := by
  let := scaleLaw_probability M hs
  have H (c : ℝ) :
      2*c * fluidLiveMean M s (fun x => f x * g x) ≤
        c^2 * fluidLiveMean M s (fun x => f x * f x) + fluidLiveMean M s (fun x => g x * g x) := by
    simp only [← integral_scaleLaw, ← integral_const_mul]
    rw [← integral_add ((scaleIntegrable (hf.mul hf)).const_mul _) (scaleIntegrable (hg.mul hg))]
    refine integral_mono ((scaleIntegrable (hf.mul hg)).const_mul _)
      (((scaleIntegrable (hf.mul hf)).const_mul _).add (scaleIntegrable (hg.mul hg))) (fun x => ?_)
    nlinarith only [sq_nonneg (c*f x-g x)]
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith only [H ρ,H (-ρ),h]

theorem scaleProduct_covariance (hs : 0 ≤ s) (he : ε < 1)
    (Rs : List (Kernel (Point d) (Point d))) (hRs : ∀ R ∈ Rs, IsMarkovKernel R)
    (hrev : ∀ R ∈ Rs, R.IsReversible M.prior)
    (hr : ∀ R ∈ Rs, ScaleMinorizes M s R ε)
    (hf : BB f) (hz : fluidLiveMean M s f = 0) :
    |fluidLiveMean M s (fun x => f x * refreshProduct M Rs (r s) f x)| ≤
      (1-ε)^Rs.length * fluidLiveMean M s (fun x => f x * f x) :=
  scale_cross hs hf (scaleProduct_bb M s Rs hRs hf) (pow_pos (sub_pos.mpr he) _)
    (scaleProduct_contraction hs he Rs hRs hrev hr hf hz)

theorem scaleMinorizes_zero (M : Model d) (s : ℝ) (R : Kernel (Point d) (Point d)) :
    ScaleMinorizes M s R 0 := by
  intro f _ hf x _
  rw [zero_mul]
  exact integral_nonneg fun y => by split <;> exact hf _

end ParticleReview
