module

public import CutoffCellIteration
public import CutoffCellWidth

/-! # The common parameter cell for a strict cut or an inflow letter (G3.26) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- An inflow uses the same parameter in the strict cut and every Metropolis attempt. -/
def wordLetter (inflow : Bool) (a : Icc (0:ℝ) 1) : WordOp :=
  if inflow then .inflow a else .cut a

/-- The outer strict-cut strip and the accepted inner perturbation of G3.26. -/
def wordCellEnvelope (M : Model d) (l u : ℝ) (x : Point d) : ℝ :=
  (M.mass ⁻¹' Ico l u).indicator (1 : Point d → ℝ) x +
    2 * ∑ i ∈ Finset.range M.T, ((attemptEnvelope M)^[i] (massCellAcceptance M l u)) x

private theorem cell_sum_properties (M : Model d) (l u : ℝ) :
    let S := fun x => ∑ i ∈ Finset.range M.T, ((attemptEnvelope M)^[i] (massCellAcceptance M l u)) x
    Measurable S ∧ (∀ x, S x ∈ Icc 0 (2^M.T-1)) ∧
      (∫ x, S x ∂M.prior) = (2^M.T-1) * ∫ x, massCellAcceptance M l u x ∂M.prior := by
  intro S
  obtain ⟨hm,h⟩ := massCellAcceptance_properties M l u
  have hpos : 0 ≤ massCellAcceptance M l u := fun x => (h x).1
  have hB (x) := (abs_of_nonneg (h x).1).trans_le (h x).2
  have hE i := iterate_attemptEnvelope_properties M i hm hpos hB
  have hg : ∑ i ∈ Finset.range M.T, (2:ℝ)^i = 2^M.T-1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num,mul_one] using geom_sum_mul (2:ℝ) M.T
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => (hE i).1), fun x => ⟨Finset.sum_nonneg
    (fun i _ => (hE i).2.1 x), ?_⟩, ?_⟩
  · rw [← hg]
    exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans (by simpa using (hE i).2.2 x)
  · rw [← hg,Finset.sum_mul]
    exact (integral_finsetSum _ (fun i _ => Integrable.of_bound (hE i).1.aestronglyMeasurable _
      (ae_of_all _ ((hE i).2.2)))).trans (Finset.sum_congr rfl fun i _ =>
        integral_iterate_attemptEnvelope M i hm hpos hB)

theorem wordCellEnvelope_properties (M : Model d) (l u : ℝ) :
    Measurable (wordCellEnvelope M l u) ∧ ∀ x, wordCellEnvelope M l u x ∈ Icc 0 (2^(M.T+1)-1) := by
  obtain ⟨hm,hb,_⟩ := cell_sum_properties M l u
  refine ⟨(measurable_one.indicator (M.measurable_mass measurableSet_Ico)).add (hm.const_mul 2), ?_⟩
  intro x
  have h := hb x
  simp only [wordCellEnvelope,pow_succ]
  by_cases hx : M.mass x ∈ Ico l u <;> simp [hx] <;> constructor <;> linarith [h.1,h.2]

theorem integral_wordCellEnvelope_le (M : Model d) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    (∫ x, wordCellEnvelope M l u x ∂M.prior) ≤ (2^(M.T+1)-1)*(u-l) := by
  let B := M.mass ⁻¹' Ico l u
  let S := fun x => ∑ i ∈ Finset.range M.T, ((attemptEnvelope M)^[i] (massCellAcceptance M l u)) x
  obtain ⟨hm,hb,hi⟩ := cell_sum_properties M l u
  have hI : Integrable S M.prior := Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun x =>
    (abs_of_nonneg (hb x).1).trans_le (hb x).2)
  have hB : MeasurableSet B := M.measurable_mass measurableSet_Ico
  have hwidth : M.prior.real B ≤ u-l := by
    dsimp [B]
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Ico,M.map_mass,measureReal_restrict_apply measurableSet_Ico]
    apply (measureReal_mono inter_subset_left (by simp)).trans
    simp [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hlu)]
  change (∫ x, B.indicator (1 : Point d → ℝ) x + 2*S x ∂M.prior) ≤ _
  have hInd : Integrable (B.indicator (1 : Point d → ℝ)) M.prior := (integrable_const (1:ℝ)).indicator hB
  rw [integral_add hInd (hI.const_mul 2), integral_indicator_one hB,
    integral_const_mul, show (∫ x, S x ∂M.prior) = _ from hi,pow_succ]
  have h0 : 0 ≤ (2:ℝ)^M.T-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  nlinarith [mul_le_mul_of_nonneg_left (integral_massCellAcceptance_le M hl hlu hu) h0]

theorem lpNorm_wordCellEnvelope_le (M : Model d) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    lpNorm (wordCellEnvelope M l u) 2 M.prior ≤ (2^(M.T+1)-1)*Real.sqrt (u-l) := by
  let E := wordCellEnvelope M l u
  let K : ℝ := 2^(M.T+1)-1
  obtain ⟨hm,h⟩ := wordCellEnvelope_properties M l u
  have hK : 0 ≤ K := (h 0).1.trans (h 0).2
  have hL : MemLp E 2 M.prior := .of_bound hm.aestronglyMeasurable K
    (ae_of_all _ fun x => (abs_of_nonneg (h x).1).trans_le (h x).2)
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg hK (Real.sqrt_nonneg _))).mp
  rw [lpNorm_two_sq_eq_integral_sq _ hm, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hlu)]
  calc
    _ ≤ ∫ x, K*E x ∂M.prior := integral_mono hL.integrable_sq
      ((hL.integrable (by norm_num)).const_mul _) (fun x => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (h x).2 (h x).1)
    _ = K*∫ x, E x ∂M.prior := integral_const_mul _ _
    _ ≤ K*(K*(u-l)) := mul_le_mul_of_nonneg_left (integral_wordCellEnvelope_le M hl hlu hu) hK
    _ = _ := by change K*(K*(u-l)) = K^2*(u-l); ring

/-- Physical perturbation of either letter, including at both endpoints of the cell. -/
theorem abs_wordLetter_sub_le_wordCellEnvelope (M : Model d) (inflow : Bool) {l u : ℝ}
    {a b : Icc (0:ℝ) 1} (ha : a.val ∈ Icc l u) (hb : b.val ∈ Icc l u)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : Point d) :
    |wordTest M f [wordLetter inflow a] x - wordTest M f [wordLetter inflow b] x| ≤ C * wordCellEnvelope M l u x := by
  let S := ∑ i ∈ Finset.range M.T, ((attemptEnvelope M)^[i] (massCellAcceptance M l u)) x
  have hS : 0 ≤ S := ((cell_sum_properties M l u).2.1 x).1
  have hc := (abs_nonneg _).trans (hC x)
  have h0 := mul_nonneg hc ((wordCellEnvelope_properties M l u).2 x).1
  have hker := abs_replacementTest_sub_le_massCellSum M ha hb hf hC x
  have hmain : 2*C*S ≤ C*wordCellEnvelope M l u x := by
    have hI := Set.indicator_nonneg (s := M.mass ⁻¹' Ico l u)
      (fun (_ : Point d) _ => (zero_le_one : (0:ℝ) ≤ 1)) x
    change 0 ≤ (M.mass ⁻¹' Ico l u).indicator (1 : Point d → ℝ) x at hI
    change 2*C*S ≤ C*((M.mass ⁻¹' Ico l u).indicator 1 x + 2*S)
    linarith [mul_nonneg hc hI]
  have hstrip (hs : M.mass x ∈ Ico l u) : C ≤ C*wordCellEnvelope M l u x := by
    simp only [wordCellEnvelope,Set.indicator_of_mem (show x ∈ M.mass ⁻¹' Ico l u from hs),Pi.one_apply]
    change C ≤ C*(1+2*S)
    nlinarith [mul_nonneg hc hS]
  by_cases h₁ : M.mass x < a <;> by_cases h₂ : M.mass x < b
  · cases inflow
    · simpa [wordLetter,wordTest,cutTest,h₁,h₂] using h0
    · simpa [wordLetter,wordTest,cutTest,h₁,h₂] using hker.trans hmain
  · have hs := hstrip ⟨hb.1.trans (le_of_not_gt h₂),h₁.trans_le ha.2⟩
    cases inflow
    · simpa [wordLetter,wordTest,cutTest,h₁,h₂] using (hC x).trans hs
    · simpa [wordLetter,wordTest,cutTest,h₁,h₂] using (show |replacementTest M _ f x| ≤ C from abs_iterate_attemptTest_le M a M.T hC x).trans hs
  · have hs := hstrip ⟨ha.1.trans (le_of_not_gt h₁),h₂.trans_le hb.2⟩
    cases inflow
    · simpa [wordLetter,wordTest,cutTest,h₁,h₂] using (hC x).trans hs
    · simpa [wordLetter,wordTest,cutTest,h₁,h₂] using (show |replacementTest M _ f x| ≤ C from abs_iterate_attemptTest_le M b M.T hC x).trans hs
  · cases inflow <;> simpa [wordLetter,wordTest,cutTest,h₁,h₂] using h0

end NestedSampling
