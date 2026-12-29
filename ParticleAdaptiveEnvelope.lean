module

public import ParticleAdaptiveRecords
public import RefreshEnvelope
public import RefreshRandomWalk

/-! # Positive comparison for the adaptive walk

G3.7 requires one deterministic operator on nonnegative tests. The
domination of increment laws is used on the prior MH kernel, and the
identity term covers the destination cutoff, even at a tied seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d) {ρ : ℝ}
variable (Q : Measure (Point d)) [IsProbabilityMeasure Q]

/-- Iterates of I + ρ R, with R the unrestricted MH move of the reference law. -/
def walkEnvelope (ρ : ℝ) (f : Point d → ℝ) : ℕ → Point d → ℝ
  | 0 => f
  | k+1 => fun x => walkEnvelope ρ f k x +
      ρ * ∫ y, walkEnvelope ρ f k y ∂randomWalkKernel M Q x

theorem walkEnvelope_properties (hQ : (randomWalkKernel M Q).Invariant M.prior)
    (hρ : 0 ≤ ρ) {f : Point d → ℝ} {B : ℝ} (hf : Measurable f)
    (hn : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) (k : ℕ) :
    let g := walkEnvelope M Q ρ f k
    Measurable g ∧ 0 ≤ g ∧ (∀ x, |g x| ≤ (1+ρ)^k * B) ∧
      (∫ x, g x ∂M.prior) = (1+ρ)^k * ∫ x, f x ∂M.prior := by
  induction k with
  | zero => simpa [walkEnvelope] using And.intro hf (And.intro hn hb)
  | succ k ih =>
    obtain ⟨hm,hp,hb',hi⟩ := ih
    let R := randomWalkKernel M Q
    let g := walkEnvelope M Q ρ f k
    let u x := ∫ y, g y ∂R x
    have hu : Measurable u := (hm.stronglyMeasurable.integral_kernel (κ := R)).measurable
    have hub (x) : |u x| ≤ (1+ρ)^k * B := by
      simpa [u] using norm_integral_le_of_norm_le_const (μ := R x) (f := g)
        (ae_of_all _ hb')
    have ig : Integrable g M.prior := .of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb')
    have iu : Integrable u M.prior := .of_bound hu.aestronglyMeasurable _ (ae_of_all _ hub)
    refine ⟨hm.add (hu.const_mul ρ),fun x => add_nonneg (hp x)
      (mul_nonneg hρ (integral_nonneg hp)),?_,?_⟩
    · intro x
      change |g x + ρ * u x| ≤ _
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_of_nonneg hρ,pow_succ',mul_assoc,add_mul,one_mul]
      exact add_le_add (hb' _) (mul_le_mul_of_nonneg_left (hub _) hρ)
    · change (∫ x, g x + ρ * u x ∂M.prior) = _
      have huπ : (∫ x, u x ∂M.prior) = ∫ x, g x ∂M.prior :=
        integral_refreshKernel M R hQ ig
      rw [integral_add ig (iu.const_mul _),integral_const_mul,huπ,hi,pow_succ']
      ring

variable {P : Measure (Point d)} [IsProbabilityMeasure P]

private theorem walkMean_le (hρ : 0 ≤ ρ) (h : P ≤ ENNReal.ofReal ρ • Q)
    {f : Point d → ℝ} {B : ℝ} (hf : Measurable f) (hn : 0 ≤ f) (hb : ∀ x, |f x| ≤ B)
    (x : Point d) :
    (∫ y, f y ∂randomWalkKernel M P x) ≤ ρ * ∫ y, f y ∂randomWalkKernel M Q x := by
  rw [integral_randomWalkKernel M P f hf hb, integral_randomWalkKernel M Q f hf hb]
  let g z := attemptPayoff M 1 f (x,z)
  have hi : Integrable g Q :=
    .of_bound ((measurable_attemptPayoff M 1 hf).comp measurable_prodMk_left).aestronglyMeasurable
      B (ae_of_all _ fun z => abs_attemptPayoff_le M 1 hb (x,z))
  have hg : 0 ≤ g := by
    intro z
    have ha := massAcceptance_mem_Icc M 1 x (x+z)
    exact add_nonneg (mul_nonneg ha.1 (hn _)) (mul_nonneg (sub_nonneg.mpr ha.2) (hn _))
  simpa only [integral_smul_measure,ENNReal.toReal_ofReal hρ,smul_eq_mul] using
    integral_mono_measure h (ae_of_all _ hg) (hi.smul_measure ENNReal.ofReal_ne_top)

/-- The bound holds for every seed and every real cut, with the same reference
test at each step. In particular, no restriction to prior-typical seeds occurs. -/
theorem refreshProduct_le_walkEnvelope (hQ : (randomWalkKernel M Q).Invariant M.prior)
    (hρ : 0 ≤ ρ) (h : P ≤ ENNReal.ofReal ρ • Q) (a : ℝ)
    {f : Point d → ℝ} {B : ℝ} (hf : Measurable f) (hn : 0 ≤ f)
    (hb : ∀ x, |f x| ≤ B) (k : ℕ) :
    refreshProduct M (List.replicate k (randomWalkKernel M P)) a f ≤
      walkEnvelope M Q ρ f k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    let R := randomWalkKernel M P
    let Rs := List.replicate k R
    have hm : ∀ r ∈ Rs, IsMarkovKernel r := by
      intro r hr
      rw [(List.mem_replicate.mp hr).2]
      infer_instance
    have hp := (refreshProduct_le_envelope M Rs hm a hf hn hb).1
    obtain ⟨hg,hgn,hgb,_⟩ := walkEnvelope_properties M Q hQ hρ hf hn hb k
    rw [List.replicate_succ]
    intro x
    exact (refreshStep_le_envelope M R a hp ih hg hgb x).trans
      (add_le_add_right (walkMean_le M Q hρ h hg hgn hgb x) _)

end ParticleReview
