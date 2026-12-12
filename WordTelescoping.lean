module

public import WordContraction
public import WordCellEnvelope

/-! # G3.28 prior L¹ continuity in every mass of a fixed physical word -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace NestedSampling
variable {d : ℕ}

/-- Changing only the parameter in one strict-cut or inflow letter costs at most the
G3.26 constant times the parameter displacement and the test's uniform bound. -/
theorem integral_abs_wordLetter_param_sub_le (M : Model d) (inflow : Bool)
    (a b : Icc (0:ℝ) 1) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ x, |wordTest M f [wordLetter inflow a] x - wordTest M f [wordLetter inflow b] x| ∂M.prior) ≤
      B * (2^(M.T+1)-1) * |a.val - b.val| := by
  let l := min a.val b.val
  let u := max a.val b.val
  have ha : a.val ∈ Icc l u := ⟨min_le_left .., le_max_left ..⟩
  have hb : b.val ∈ Icc l u := ⟨min_le_right .., le_max_right ..⟩
  have h0 := (abs_nonneg _).trans (hB 0)
  have hE := wordCellEnvelope_properties M l u
  have hI : Integrable (wordCellEnvelope M l u) M.prior :=
    .of_bound hE.1.aestronglyMeasurable _ (ae_of_all _ fun x =>
      (abs_of_nonneg (hE.2 x).1).trans_le (hE.2 x).2)
  calc
    _ ≤ ∫ x, B * wordCellEnvelope M l u x ∂M.prior := integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) (hI.const_mul _) (ae_of_all _ fun x =>
        abs_wordLetter_sub_le_wordCellEnvelope M inflow ha hb hf hB x)
    _ = B * ∫ x, wordCellEnvelope M l u x ∂M.prior := integral_const_mul _ _
    _ ≤ B * ((2^(M.T+1)-1) * (u-l)) := mul_le_mul_of_nonneg_left (integral_wordCellEnvelope_le M
      (le_min a.2.1 b.2.1) (ha.1.trans ha.2) (max_le a.2.2 b.2.2)) h0
    _ = _ := by simp only [l,u,max_sub_min_eq_abs,abs_sub_comm b.val a.val,mul_assoc]

private theorem word_cons_eq (M : Model d) (f : Point d → ℝ) (op : WordOp) (w : List WordOp) :
    wordTest M f (op :: w) = wordTest M (wordTest M f w) [op] := by
  cases op <;> rfl

/-- For any fixed template, each occurrence can use its own parameter index. The same
letter kind and the same bounded Borel leaf are used on both sides (G3.28). -/
theorem integral_abs_wordTest_param_sub_le (M : Model d) {ι : Type*} (w : List (Bool × ι))
    (a b : ι → Icc (0:ℝ) 1) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ x, |wordTest M f (w.map (fun p => wordLetter p.1 (a p.2))) x -
      wordTest M f (w.map (fun p => wordLetter p.1 (b p.2))) x| ∂M.prior) ≤
      B * (2^(M.T+1)-1) * (w.map (fun p => |(a p.2).val - (b p.2).val|)).sum := by
  induction w with
  | nil => simp
  | cons p w ih =>
    let A := wordTest M f (w.map (fun q => wordLetter q.1 (a q.2)))
    let D := wordTest M f (w.map (fun q => wordLetter q.1 (b q.2)))
    let α := wordLetter p.1 (a p.2)
    let β := wordLetter p.1 (b p.2)
    let U := wordTest M A [α]
    let V := wordTest M D [α]
    let W := wordTest M D [β]
    have hA := wordTest_measurable_bound M hf hB (w.map (fun q => wordLetter q.1 (a q.2)))
    have hD := wordTest_measurable_bound M hf hB (w.map (fun q => wordLetter q.1 (b q.2)))
    have hint {g : Point d → ℝ} (hm : Measurable g) (hb : ∀ x, |g x| ≤ B) (op : WordOp) :
        Integrable (wordTest M g [op]) M.prior := by
      obtain ⟨m,h⟩ := wordTest_measurable_bound M hm hb [op]
      exact .of_bound m.aestronglyMeasurable _ (ae_of_all _ h)
    have hU : Integrable U M.prior := hint hA.1 hA.2 α
    have hV : Integrable V M.prior := hint hD.1 hD.2 α
    have hW : Integrable W M.prior := hint hD.1 hD.2 β
    have hdiff (x) : |A x - D x| ≤ B+B := (abs_sub ..).trans (add_le_add (hA.2 x) (hD.2 x))
    have hfixed := integral_abs_wordOp_le M α (f := fun x => A x - D x) (hA.1.sub hD.1) hdiff
    rw [wordOp_sub M α hA.1 hD.1 hA.2 hD.2] at hfixed
    simp only [List.map_cons, List.sum_cons]
    rw [word_cons_eq M f α _, word_cons_eq M f β _]
    change (∫ x, |U x - W x| ∂M.prior) ≤ _
    calc
      _ ≤ ∫ x, |U x - V x| + |V x - W x| ∂M.prior := integral_mono_of_nonneg
        (ae_of_all _ fun _ => abs_nonneg _) (((hU.sub hV).abs).add (hV.sub hW).abs)
        (ae_of_all _ fun x => abs_sub_le _ _ _)
      _ = _ := integral_add (hU.sub hV).abs (hV.sub hW).abs
      _ ≤ (∫ x, |A x - D x| ∂M.prior) + B * (2^(M.T+1)-1) * |(a p.2).val - (b p.2).val| :=
        add_le_add hfixed (integral_abs_wordLetter_param_sub_le M p.1 (a p.2) (b p.2) hD.1 hD.2)
      _ ≤ _ := by rw [mul_add, add_comm]; exact add_le_add_right ih _

end NestedSampling
