module

public import ParticleFamilyIncidence
import MovingCutTimeModulus
import FluidTrim
import RefreshSourceBound

/-! # Family weighting of the deterministic-cut discrepancy

G1, step 4. Split the families at size N^(1/4). Small families cost the
unmarked count discrepancy times this threshold. Large families cost the
third moment divided by the threshold. This works for signed marks even when
the weights and mark values depend on the entire realisation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem weighted_small_large {B D T W E : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hT : 0 < T) (hW : |W| ≤ B*D) (hE : |E| ≤ 3*B*D) :
    |W*E| ≤ B*T*|E| + (3*B^2/T)*D^3 := by
  rw [abs_mul]
  rcases le_total D T with h|h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (hW.trans (mul_le_mul_of_nonneg_left h hB)) (abs_nonneg _)) (by positivity)
  · apply le_add_of_nonneg_of_le (by positivity)
    apply (mul_le_mul hW hE (abs_nonneg _) (by positivity)).trans
    rw [div_mul_eq_mul_div,le_div_iff₀ hT]
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ B*D*(3*B*D))).trans_eq (by ring)

private theorem count_grid_error (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Icc 0 H) :
    let N := population n
    let g := cutTest M (r s) (fun _ => 1)
    let Z := supError H (fun ω u => S.centeredRecord n ω u g)
    |1 - S.recordMean n ω (completed n s) g| + 2/N ≤ (‖Z ω‖ + 3)/Real.sqrt N := by
  intro N g Z
  have hN : 0 < N := by unfold N population; positivity
  have hR := Real.sqrt_pos.mpr hN
  obtain ⟨hg,bg⟩ := movingCut_test_bound M (f := fun _ => 1) measurable_const
    (fun _ => le_of_eq abs_one) (r s)
  have hw : |S.centeredRecord n ω s g| ≤ ‖Z ω‖ := by
    apply le_trans _ (le_abs_self (Z ω))
    exact le_ciSup (f := fun u : ClockInterval H => |S.centeredRecord n ω u g|)
      ⟨2*Real.sqrt N*(1+H),forall_mem_range.mpr fun u =>
        (S.abs_centeredRecord_le n ω u.2.1 hg bg).trans (by
          simpa using mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) u.2.2)
            (by positivity : 0 ≤ 2 * Real.sqrt (population n)))⟩ ⟨s,hs⟩
  have hz : |1 - S.recordAt n ω s g| ≤ ‖Z ω‖ / Real.sqrt N := by
    rw [abs_sub_comm,le_div_iff₀' hR]
    unfold g at *
    rwa [RefreshSchedule.centeredRecord,fluidRecordMean_cutTest,fluidLiveMean_one M hs.1,
      abs_mul,abs_of_pos hR] at hw
  have hsmall : |S.recordAt n ω s g - S.recordMean n ω (completed n s) g| ≤ 1/N := by
    unfold RefreshSchedule.recordAt
    dsimp only
    split
    · rw [sub_self,abs_zero]; positivity
    rw [add_sub_cancel_left,abs_div,abs_of_pos hN,abs_mul]
    have hθ : 0 ≤ N*s - completed n s := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le hs.1))
    rw [abs_of_nonneg hθ]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right hθ (bg _)).trans
      (Nat.self_sub_floor_lt_one _).le) hN.le
  refine (add_le_add ((abs_sub_le _ (S.recordAt n ω s g) _).trans (add_le_add hz hsmall))
    le_rfl).trans ?_
  have hle : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_iff]
    have hn : 1 ≤ N := by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨hN.le,le_self_pow₀ hn (by decide)⟩
  rw [add_div]
  linarith only [one_div_le_one_div_of_le hR hle,show 2/N = 2*(1/N) by ring,
    show 3/Real.sqrt N = 3*(1/Real.sqrt N) by ring]

/-- A common L¹ rate for a weighted discrepancy, uniform in the deterministic
time. Bound the weights, the individual errors and the aggregate discrepancy. -/
theorem weighted_rate_of_moment (hrev : S.Reversible) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n (D : Label n → Noise M.toSamplerData n → ℝ),
      (∀ a ω, 0 ≤ D a ω) →
      Integrable (fun ω => (∑ a, D a ω ^ 3) / population n) (runLaw M.toSamplerData n) →
      (∫ ω, (∑ a, D a ω ^ 3) / population n ∂runLaw M.toSamplerData n) ≤
        Real.exp (2*H*(2^(3:ℕ)-1)) →
      ∀ (s : ℝ), s ∈ Icc 0 H →
      ∀ X : Noise M.toSamplerData n → ℝ, Measurable X →
      (∀ ω, ∃ W E : Label n → ℝ,
        X ω = (∑ a, W a * E a) / population n ∧
        (∀ a, |W a| ≤ B * D a ω) ∧
        (∀ a, |E a| ≤ 3 * B * D a ω) ∧
        (∑ a, |E a|) / population n ≤ B * (|1 - S.recordMean n ω (completed n s)
          (cutTest M (r s) (fun _ => 1))| + 2/population n)) →
      Integrable X (runLaw M.toSamplerData n) ∧
      (∫ ω, |X ω| ∂runLaw M.toSamplerData n) ≤ R/Real.sqrt (Real.sqrt (population n)) := by
  obtain ⟨K,hK,hrec⟩ := S.centeredRecord_sup_moment hrev 1 (by decide) hH
  let A := Real.exp (2*H*(2^(3:ℕ)-1))
  have hA : 0 < A := Real.exp_pos _
  refine ⟨B^2*(K+3)+3*B^2*A,by positivity,?_⟩
  intro n D hDpos hI hM s hs X hX hx
  let μ := runLaw M.toSamplerData n
  let N := population n
  let T := Real.sqrt (Real.sqrt N)
  let g := cutTest M (r s) (fun _ => 1)
  let Z := supError H (fun ω u => S.centeredRecord n ω u g)
  let L := fun ω => (∑ a, D a ω ^ 3) / population n
  have hN : 0 < N := by unfold N population; positivity
  have hT : 0 < T := by unfold T; positivity
  have hT2 : T^2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
  obtain ⟨hg,bg⟩ := movingCut_test_bound M (f := fun _ => 1) measurable_const
    (fun _ => le_of_eq abs_one) (r s)
  obtain ⟨hm,hl⟩ := hrec n hg bg
  have hi : Integrable (fun ω => ‖Z ω‖) μ := (hm.integrable (by norm_num)).norm
  have hz : (∫ ω, ‖Z ω‖ ∂μ) ≤ K := by
    rw [← lpNorm_one_eq_integral_norm hm.aestronglyMeasurable]
    simpa using hl
  obtain ⟨hL,hL'⟩ : Integrable L μ ∧ (∫ ω, L ω ∂μ) ≤ A :=
    ⟨hI,hM⟩
  let Y := fun ω => (B^2/T)*(‖Z ω‖+3) + (3*B^2/T)*L ω
  have hi₁ : Integrable (fun ω => B^2/T * (‖Z ω‖+3)) μ :=
    (hi.add (integrable_const (3:ℝ))).const_mul (B^2/T)
  have hi₂ := hL.const_mul (3*B^2/T)
  have hY : Integrable Y μ := hi₁.add hi₂
  have hbound (ω) : |X ω| ≤ Y ω := by
    obtain ⟨W,E,he,hw,hE,hd⟩ := hx ω
    rw [he,abs_div,abs_of_pos hN]
    apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun a _ => weighted_small_large hB (hDpos a ω) hT (hw a) (hE a))) hN.le).trans
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,add_div,mul_div_assoc,mul_div_assoc]
    apply add_le_add _ le_rfl
    apply (mul_le_mul_of_nonneg_left (hd.trans
      (mul_le_mul_of_nonneg_left (count_grid_error S n ω hs) hB)) (by positivity : 0 ≤ B*T)).trans_eq
    change B*T*(B*((‖Z ω‖+3)/Real.sqrt N)) = B^2/T*(‖Z ω‖+3)
    rw [← hT2]
    field_simp
  have hIX : Integrable X μ := hY.mono' hX.aestronglyMeasurable (ae_of_all _ hbound)
  refine ⟨hIX,(integral_mono hIX.abs hY hbound).trans ?_⟩
  unfold Y
  rw [integral_add hi₁ hi₂,integral_const_mul,integral_const_mul,
    integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hz le_rfl) (by positivity : 0 ≤ B^2/T))
    (mul_le_mul_of_nonneg_left hL' (by positivity : 0 ≤ 3*B^2/T))).trans_eq
      (by unfold T N; ring)

theorem family_weighted_rate (hrev : S.Reversible) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n (s : ℝ), s ∈ Icc 0 H →
      ∀ X : Noise M.toSamplerData n → ℝ, Measurable X →
      (∀ ω, ∃ W E : Label n → ℝ,
        X ω = (∑ a, W a * E a) / population n ∧
        (∀ a, |W a| ≤ B * familyRecordCount S n (completed n H) a ω) ∧
        (∀ a, |E a| ≤ 3 * B * familyRecordCount S n (completed n H) a ω) ∧
        (∑ a, |E a|) / population n ≤ B * (|1 - S.recordMean n ω (completed n s)
          (cutTest M (r s) (fun _ => 1))| + 2/population n)) →
      Integrable X (runLaw M.toSamplerData n) ∧
      (∫ ω, |X ω| ∂runLaw M.toSamplerData n) ≤ R/Real.sqrt (Real.sqrt (population n)) := by
  obtain ⟨R,hR,hr⟩ := weighted_rate_of_moment S hrev hH hB
  refine ⟨R,hR,?_⟩
  intro n
  obtain ⟨hi,hm⟩ := familyRecordCount_average_moments S hH 3 n
  exact hr n (familyRecordCount S n (completed n H))
    (fun a ω => zero_le_one.trans (familyRecordCount_bounds S n _ a ω).1) hi hm

end ParticleReview
