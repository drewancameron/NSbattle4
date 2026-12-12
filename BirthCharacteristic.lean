module

public import BirthBracket
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Conditional characteristic functions of the birth innovations -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace NestedSampling
variable {d : ℕ}

/-- Taylor expansion for one conditionally centred real increment. The quadratic
coefficient is its conditional second moment and the error is uniform a.e. -/
theorem conditional_charFun_quadratic {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀) {X : Ω → ℝ}
    (hX : Measurable X) {B : ℝ} (hb : ∀ ω, |X ω| ≤ B) (hzero : μ[X | m] =ᵐ[μ] 0)
    (u : ℝ) : ∀ᵐ ω ∂μ,
    ‖μ[fun x => Complex.exp ((u * X x : ℝ) * Complex.I) | m] ω -
      (1 - (u^2/2 : ℝ) * (μ[X * X | m] ω : ℂ))‖ ≤
      (|u| * B)^3 * Real.exp (|u| * B) := by
  let a : ℂ := u * Complex.I
  let b : ℂ := -((u^2/2 : ℝ) : ℂ)
  let L := ContinuousLinearMap.toSpanSingleton ℝ a
  let Q := ContinuousLinearMap.toSpanSingleton ℝ b
  let P := (fun _ : Ω => (1 : ℂ)) + L ∘ X + Q ∘ (X * X)
  let E := fun x => Complex.exp ((u * X x : ℝ) * Complex.I)
  have hi : Integrable X μ := .of_bound hX.aestronglyMeasurable B (ae_of_all _ hb)
  have hi₂ : Integrable (X * X) μ := hi.bdd_mul hX.aestronglyMeasurable (ae_of_all _ hb)
  have hi₁ := (integrable_const (μ := μ) (1 : ℂ)).add (L.integrable_comp hi)
  have hiP : Integrable P μ := hi₁.add (Q.integrable_comp hi₂)
  have hiE : Integrable E μ := by
    apply Integrable.of_bound (C := 1)
    · exact (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (hX.const_mul u)).mul_const _)).aestronglyMeasurable
    · exact ae_of_all _ fun x => by simp only [E, Complex.norm_exp_ofReal_mul_I, le_refl]
  have hP : μ[P | m] =ᵐ[μ] (fun x => 1 - (u^2/2 : ℝ) * (μ[X * X | m] x : ℂ)) := by
    filter_upwards [condExp_add hi₁ (Q.integrable_comp hi₂) m,
      condExp_add (integrable_const (μ := μ) (1 : ℂ)) (L.integrable_comp hi) m,
      L.comp_condExp_comm (m := m) hi, Q.comp_condExp_comm (m := m) hi₂, hzero] with x h₁ h₂ h₃ h₄ hz
    change μ[P | m] x = _ + _ at h₁
    simp only [Function.comp_def] at h₃ h₄
    rw [h₁, h₂, Pi.add_apply, condExp_const hm, ← h₃, ← h₄]
    change μ[X | m] x = 0 at hz
    simp [hz, L, Q, b, Complex.real_smul]
    ring
  have hrem (x : Ω) : ‖(E-P) x‖ ≤ (|u| * B)^3 * Real.exp (|u| * B) := by
    let z : ℂ := (u * X x : ℝ) * Complex.I
    have hz : ‖z‖ ≤ |u| * B := by simpa [z, abs_mul] using mul_le_mul_of_nonneg_left (hb x) (abs_nonneg u)
    have heq : P x = ∑ j ∈ Finset.range 3, z^j / j.factorial := by
      simp [P, L, Q, a, b, z, Complex.real_smul, Finset.sum_range_succ, Nat.factorial]
      ring_nf
      simp [Complex.I_sq]
      ring
    change ‖Complex.exp z - P x‖ ≤ _
    rw [heq]
    exact (Complex.norm_exp_sub_sum_le_norm_mul_exp z 3).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 3) (Real.exp_le_exp.mpr hz)
        (Real.exp_pos _).le (pow_nonneg ((norm_nonneg _).trans hz) _))
  filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := m) (μ := μ) (ae_of_all _ hrem),
    condExp_sub hiE hiP m, hP] with x hx hs hp
  rwa [hs, Pi.sub_apply, hp] at hx

/-- For birth k+1, condition on the completed history through event k. -/
theorem birth_conditional_charFun_quadratic (D : SamplerData d) (n k : ℕ)
    (f : Point d → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (u : ℝ) :
    let X := birthInnovation D n k f
    let μ := runLaw D n
    let F := completedFiltration D n k
    ∀ᵐ ω ∂μ, ‖μ[fun x => Complex.exp ((u * X x : ℝ) * Complex.I) | F] ω -
      (1 - (u^2/2 : ℝ) * (μ[X * X | F] ω : ℂ))‖ ≤
      (|u| * (2*B))^3 * Real.exp (|u| * (2*B)) :=
  conditional_charFun_quadratic ((completedFiltration D n).le k)
    ((measurable_birthInnovation_completed D n k f hf ⟨B,hb⟩).mono
      ((completedFiltration D n).le _) le_rfl)
    (abs_birthInnovation_le D n k f hb) (condExp_birthInnovation_completed D n k f hf ⟨B,hb⟩) u


/-- Conditional characteristic factors can be replaced one by one even under
a bounded observable of the initial sigma algebra. The errors are measured in
row expectation and the comparison factors are deterministic contractions. -/
theorem integral_adapted_prod_sub_prod_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (A : Ω → ℂ) (hA : Measurable[F 0] A) (bA : ∀ ω, ‖A ω‖ ≤ 1)
    (Y : ℕ → Ω → ℂ) (hY : ∀ k, Measurable[F (k+1)] (Y k)) (bY : ∀ k ω, ‖Y k ω‖ ≤ 1)
    (z : ℕ → ℂ) (bz : ∀ k, ‖z k‖ ≤ 1) (K : ℕ) :
    ‖(∫ ω, A ω * ∏ k ∈ Finset.range K, Y k ω ∂μ) -
      (∫ ω, A ω ∂μ) * ∏ k ∈ Finset.range K, z k‖ ≤
      ∑ k ∈ Finset.range K, ∫ ω, ‖μ[Y k | F k] ω - z k‖ ∂μ := by
  let W (k : ℕ) (ω : Ω) := A ω * ∏ j ∈ Finset.range k, Y j ω
  have hW (k) : Measurable[F k] (W k) :=
    (hA.mono (F.mono (Nat.zero_le k)) le_rfl).mul
      (Finset.measurable_prod _ fun j hj => (hY j).mono (F.mono (Finset.mem_range.mp hj)) le_rfl)
  have bW (k ω) : ‖W k ω‖ ≤ 1 := by
    simp only [W, norm_mul, norm_prod]
    exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (bA ω)).trans
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => bY j ω))
  have iW (k) : Integrable (W k) μ := .of_bound
    ((hW k).mono (F.le _) le_rfl).aestronglyMeasurable 1 (ae_of_all _ (bW k))
  have iY (k) : Integrable (Y k) μ := .of_bound
    ((hY k).mono (F.le _) le_rfl).aestronglyMeasurable 1 (ae_of_all _ (bY k))
  have succ (k ω) : W (k+1) ω = W k ω * Y k ω := by simp [W, Finset.prod_range_succ, mul_assoc]
  have step (k) : ‖(∫ ω, W (k+1) ω ∂μ) - (∫ ω, W k ω ∂μ) * z k‖ ≤
      ∫ ω, ‖μ[Y k | F k] ω - z k‖ ∂μ := by
    let C := μ[Y k | F k]
    have hmul : μ[W k * Y k | F k] =ᵐ[μ] W k * C :=
      condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
        (hW k).stronglyMeasurable (show Integrable (fun ω => W k ω * Y k ω) μ from (iW (k+1)).congr (ae_of_all _ (succ k))) (iY k)
    have hp : (∫ ω, W (k+1) ω ∂μ) = ∫ ω, W k ω * C ω ∂μ := by
      simp_rw [succ]
      exact (integral_condExp (f := W k * Y k) (μ := μ) (F.le k)).symm.trans
        (integral_congr_ae hmul)
    have hC : Integrable C μ := integrable_condExp
    have iWC : Integrable (fun ω => W k ω * C ω) μ := integrable_condExp.congr hmul
    rw [hp, ← integral_mul_const, ← integral_sub iWC ((iW k).mul_const _)]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono (iWC.sub ((iW k).mul_const _)).norm (hC.sub (integrable_const _)).norm
    intro ω
    change ‖W k ω * C ω - W k ω * z k‖ ≤ ‖C ω - z k‖
    rw [← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (bW k ω)
  change ‖(∫ ω, W K ω ∂μ) - _‖ ≤ _
  induction K with
  | zero => simp [W]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    apply (norm_sub_le_norm_sub_add_norm_sub _ ((∫ ω, W k ω ∂μ) * z k) _).trans
    rw [← sub_mul, norm_mul, add_comm (∑ _ ∈ _, _) _]
    exact add_le_add (step k) ((mul_le_of_le_one_right (norm_nonneg _) (bz k)).trans ih)

end NestedSampling
