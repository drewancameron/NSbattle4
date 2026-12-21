module

public import RefreshOrbitMoment

/-! # G3.43 for finite linear combinations of normalized refreshment words -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling.RefreshSchedule
variable {d m l : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem centeredRecord_linearCombination (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ)
    (c : Fin l → ℝ) (f : Fin l → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i x, |f i x| ≤ 1) :
    S.centeredRecord n ω t (fun x => ∑ i, c i * f i x) =
      ∑ i, c i * S.centeredRecord n ω t (f i) := by
  have hc : fluidRecordMean M t (fun x => ∑ i, c i * f i x) =
      ∑ i, c i * fluidRecordMean M t (f i) := by
    simp_rw [← integral_fluidRecordLaw]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro i _
      exact (show Integrable (f i) _ from .of_bound
        (hf i).aestronglyMeasurable 1 (ae_of_all _ (hb i))).const_mul _
  have hr (j : ℕ) : S.recordMean n ω j (fun x => ∑ i, c i * f i x) =
      ∑ i, c i * S.recordMean n ω j (f i) := by
    simp only [recordMean,liveMean,mul_add,Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.sum_comm, Finset.sum_div] <;>
      apply Finset.sum_congr rfl <;> intro i _ <;> rw [← Finset.mul_sum, mul_div_assoc]
  have ha : S.recordAt n ω t (fun x => ∑ i, c i * f i x) =
      ∑ i, c i * S.recordAt n ω t (f i) := by
    simp only [recordAt,hr]
    split
    · rfl
    · simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  simp only [centeredRecord,ha,hc,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem measurable_centeredRecord_bounded_sup (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (supError H (fun ω t => S.centeredRecord n ω t f)) := by
  have hc : 0 < C+1 := by linarith [(abs_nonneg _).trans (hb 0)]
  let g := fun x => f x / (C+1)
  have bg (x) : |g x| ≤ 1 := by
    rw [show g x = _ from rfl,abs_div,abs_of_pos hc,div_le_one hc]
    exact (hb x).trans (by linarith)
  have he : (fun x => (C+1)*g x) = f := by
    funext x
    dsimp [g]
    field_simp
  have eq : supError H (fun ω t => S.centeredRecord n ω t f) =
      fun ω => (C+1)*supError H (fun ω t => S.centeredRecord n ω t g) ω := by
    funext ω
    unfold supError
    rw [Real.mul_iSup_of_nonneg hc.le]
    apply iSup_congr
    intro t
    rw [← abs_of_pos hc, ← abs_mul, ← S.centeredRecord_mul,he]
  rw [eq]
  exact measurable_const.mul (S.measurable_centeredRecord_unit_sup n hH (hf.div_const _) bg)

variable [NeZero m] {F : Fin m → Point d → ℝ} {H : ℝ} {k : ℕ}

/-- On each row and run the same word supremum controls all finite combinations. -/
theorem centeredRecord_wordSum_le (hF : ∀ i, Measurable (F i))
    (hb : ∀ i x, |F i x| ≤ 1) (hH : 0 ≤ H) (n : ℕ) (ω : Noise M.toSamplerData n)
    (z : Fin l → WordOrbitIndex m k) (c : Fin l → ℝ) :
    supError H (fun ω t => S.centeredRecord n ω t
      (fun x => ∑ i, c i * S.wordOrbitTest F (z i) x)) ω ≤
      (∑ i, |c i|) * ⨆ t : ClockInterval H, S.wordOrbitRecord F k n ω t := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hz i := S.wordOrbitTest_properties hF hb (z i)
  apply ciSup_le
  intro t
  dsimp only
  rw [S.centeredRecord_linearCombination n ω t c (fun i => S.wordOrbitTest F (z i))
    (fun i => (hz i).1) (fun i => (hz i).2),Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (S.le_wordOrbitRecord hF hb ω t.2.1 (z i)).trans
    (le_ciSup (f := fun t : ClockInterval H => S.wordOrbitRecord F k n ω t)
      ⟨_,forall_mem_range.mpr fun t => (S.wordOrbitRecord_bounds hF hb k n ω t.2).2⟩ t)

/-- Transfer any G3.43 orbit estimate without changing the constant. -/
theorem centeredRecord_wordSum_moment (hF : ∀ i, Measurable (F i))
    (hb : ∀ i x, |F i x| ≤ 1) (hH : 0 ≤ H) (n : ℕ)
    (z : Fin l → WordOrbitIndex m k) (c : Fin l → ℝ)
    {p : ENNReal} {C : ℝ}
    (horb : let X := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord F k n ω t
            MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C) :
    let Y := supError H (fun ω t => S.centeredRecord n ω t
      (fun x => ∑ i, c i * S.wordOrbitTest F (z i) x))
    MemLp Y p (runLaw M.toSamplerData n) ∧
      lpNorm Y p (runLaw M.toSamplerData n) ≤ (∑ i, |c i|) * C := by
  intro Y
  let A := ∑ i, |c i|
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let X := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord F k n ω t
  have hz i := S.wordOrbitTest_properties hF hb (z i)
  have hm : Measurable Y := by
    apply S.measurable_centeredRecord_bounded_sup n hH _ (C := A)
    · intro x
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) ((hz i).2 x)
    · exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hz i).1
  have hd (ω) : ‖Y ω‖ ≤ (A • X) ω := by
    have hpos : 0 ≤ Y ω := Real.iSup_nonneg (f := fun t : ClockInterval H =>
      |S.centeredRecord n ω t (fun x => ∑ i, c i * S.wordOrbitTest F (z i) x)|)
      fun _ => abs_nonneg _
    rw [Real.norm_of_nonneg hpos]
    exact S.centeredRecord_wordSum_le hF hb hH n ω z c
  have hX : MemLp (A • X) p (runLaw M.toSamplerData n) := horb.1.const_smul _
  refine ⟨hX.mono' hm.aestronglyMeasurable (ae_of_all _ hd),(lpNorm_mono_real hX hd).trans ?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left horb.2 ha


/-- G3.43 for finite linear combinations, at every positive integer moment order.
One constant works for all lengths, coefficients, depths, rows and unit leaf families. -/
theorem centeredRecord_wordSum_uniform_of_source (hrev : S.Reversible)
    (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) {B : ℝ} (hB : 0 ≤ B)
    (hsrc : ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n,
        MemLp (S.wordOrbitSource F k n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (S.wordOrbitSource F k n H) p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (i₁ : Fin m), F i₁ = (fun _ => 1) →
      ∀ k n l (z : Fin l → WordOrbitIndex m k) (c : Fin l → ℝ),
        let Y := supError H (fun ω t => S.centeredRecord n ω t
          (fun x => ∑ i, c i * S.wordOrbitTest F (z i) x))
        MemLp Y p (runLaw M.toSamplerData n) ∧
          lpNorm Y p (runLaw M.toSamplerData n) ≤ (∑ i, |c i|) * (C*((k:ℝ)+1)^2) := by
  obtain ⟨C,hC,h⟩ := S.wordOrbitRecord_uniform_order_of_source hrev p hp hH hB hsrc
  refine ⟨C,hC,?_⟩
  intro F hF hb i₁ h₁ k n l z c
  exact S.centeredRecord_wordSum_moment hF hb hH n z c (h F hF hb i₁ h₁ k n)

end NestedSampling.RefreshSchedule
