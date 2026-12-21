module

public import RefreshWordContraction
public import WordDifferenceClass
import RefreshApplications

/-! # Comparing two mixed words of an ordered reversible schedule (G4.13 and G4.29)

The common inflow prefix is arbitrarily long. Only the letters after that
prefix contribute to the radius, since the outer letters contract prior L¹.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling.RefreshSchedule
variable {d m k j : ℕ} {M : Model d} {δ : ℝ} (S : RefreshSchedule M)

theorem integral_abs_wordLetter_param_sub_le (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (inflow : Bool) (a b : Icc (0:ℝ) 1) {f : Point d → ℝ} (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ 1) :
    (∫ x, |refreshWordTest M S.moves f [wordLetter inflow a] x -
      refreshWordTest M S.moves f [wordLetter inflow b] x| ∂M.prior) ≤
      (2^(M.T+1)-1) * |a.val - b.val| := by
  let l := min a.val b.val
  let u := max a.val b.val
  have ha : a.val ∈ Icc l u := ⟨min_le_left .., le_max_left ..⟩
  have hb : b.val ∈ Icc l u := ⟨min_le_right .., le_max_right ..⟩
  have hE := refreshCutoffEnvelope_properties M S.moves S.markov_moves l u
  have hI : Integrable (refreshCutoffEnvelope M S.moves l u) M.prior :=
    .of_bound hE.1.aestronglyMeasurable _ (ae_of_all _ fun x =>
      (abs_of_nonneg (hE.2 x).1).trans_le (hE.2 x).2)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hI (ae_of_all _ fun x =>
    S.abs_wordLetter_sub_le inflow ha hb hf hB x)).trans_eq ?_
  rw [integral_refreshCutoffEnvelope M S.moves S.markov_moves hInv
    (le_min a.2.1 b.2.1) (ha.1.trans ha.2) (max_le a.2.2 b.2.2),S.length_moves]
  simp only [u,max_sub_min_eq_abs,abs_sub_comm b.val a.val]

private theorem word_cons_eq (f : Point d → ℝ) (op : WordOp) (w : List WordOp) :
    refreshWordTest M S.moves f (op :: w) = refreshWordTest M S.moves (refreshWordTest M S.moves f w) [op] := by
  cases op <;> rfl

/-- For any fixed template, each occurrence can use its own parameter index. The same
letter kind and the same bounded Borel leaf are used on both sides (G3.28). -/
theorem integral_abs_wordTest_param_sub_le (hrev : S.Reversible)
    {ι : Type*} (w : List (Bool × ι))
    (a b : ι → Icc (0:ℝ) 1) {f : Point d → ℝ} (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ 1) :
    (∫ x, |refreshWordTest M S.moves f (w.map (fun p => wordLetter p.1 (a p.2))) x -
      refreshWordTest M S.moves f (w.map (fun p => wordLetter p.1 (b p.2))) x| ∂M.prior) ≤
      (2^(M.T+1)-1) * (w.map (fun p => |(a p.2).val - (b p.2).val|)).sum := by
  induction w with
  | nil => simp
  | cons p w ih =>
    let A := refreshWordTest M S.moves f (w.map (fun q => wordLetter q.1 (a q.2)))
    let D := refreshWordTest M S.moves f (w.map (fun q => wordLetter q.1 (b q.2)))
    let α := wordLetter p.1 (a p.2)
    let β := wordLetter p.1 (b p.2)
    let U := refreshWordTest M S.moves A [α]
    let V := refreshWordTest M S.moves D [α]
    let W := refreshWordTest M S.moves D [β]
    have hA := refreshWordTest_measurable_bound M S.moves S.markov_moves hf hB (w.map (fun q => wordLetter q.1 (a q.2)))
    have hD := refreshWordTest_measurable_bound M S.moves S.markov_moves hf hB (w.map (fun q => wordLetter q.1 (b q.2)))
    have hint {g : Point d → ℝ} (hm : Measurable g) (hb : ∀ x, |g x| ≤ 1) (op : WordOp) :
        Integrable (refreshWordTest M S.moves g [op]) M.prior := by
      obtain ⟨m,h⟩ := refreshWordTest_measurable_bound M S.moves S.markov_moves hm hb [op]
      exact .of_bound m.aestronglyMeasurable _ (ae_of_all _ h)
    have hU : Integrable U M.prior := hint hA.1 hA.2 α
    have hV : Integrable V M.prior := hint hD.1 hD.2 α
    have hW : Integrable W M.prior := hint hD.1 hD.2 β
    have hdiff (x) : |A x - D x| ≤ 1+1 := (abs_sub ..).trans (add_le_add (hA.2 x) (hD.2 x))
    have hfixed := S.integral_abs_wordOp_le hrev α (f := fun x => A x - D x) (hA.1.sub hD.1) hdiff
    rw [S.wordOp_sub α hA.1 hD.1 hA.2 hD.2] at hfixed
    simp only [List.map_cons, List.sum_cons]
    rw [S.word_cons_eq f α _, S.word_cons_eq f β _]
    change (∫ x, |U x - W x| ∂M.prior) ≤ _
    calc
      _ ≤ ∫ x, |U x - V x| + |V x - W x| ∂M.prior := integral_mono_of_nonneg
        (ae_of_all _ fun _ => abs_nonneg _) (((hU.sub hV).abs).add (hV.sub hW).abs)
        (ae_of_all _ fun x => abs_sub_le _ _ _)
      _ = _ := integral_add (hU.sub hV).abs (hV.sub hW).abs
      _ ≤ (∫ x, |A x - D x| ∂M.prior) + (2^(M.T+1)-1) * |(a p.2).val - (b p.2).val| :=
        add_le_add hfixed (S.integral_abs_wordLetter_param_sub_le (S.invariant_moves hrev) p.1 (a p.2) (b p.2) hD.1 hD.2)
      _ ≤ _ := by rw [mul_add, add_comm]; exact add_le_add_right ih _

def wordDifferenceTest (F : Fin m → Point d → ℝ) (z : WordDifferenceIndex m k j δ) :=
  fun x => refreshWordTest M S.moves (F z.leaf) z.leftWord x - refreshWordTest M S.moves (F z.leaf) z.rightWord x

theorem wordDifferenceTest_properties {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (z : WordDifferenceIndex m k j δ) :
    Measurable (S.wordDifferenceTest F z) ∧ ∀ x, |S.wordDifferenceTest F z x| ≤ 2 := by
  obtain ⟨ha,h⟩ := refreshWordTest_measurable_bound M S.moves S.markov_moves (hF z.leaf) (hb _) z.leftWord
  obtain ⟨hb',h'⟩ := refreshWordTest_measurable_bound M S.moves S.markov_moves (hF z.leaf) (hb _) z.rightWord
  exact ⟨ha.sub hb', fun x => (abs_sub ..).trans (by linarith [h x,h' x])⟩

theorem wordDifferenceTest_prepend {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (z : WordDifferenceIndex m k j δ)
    (a : Icc (0:ℝ) 1) : S.wordDifferenceTest F (z.prepend a) =
      refreshWordTest M S.moves (S.wordDifferenceTest F z) [.inflow a] := by
  obtain ⟨ha,h⟩ := refreshWordTest_measurable_bound M S.moves S.markov_moves (hF z.leaf) (hb _) z.leftWord
  obtain ⟨hb',h'⟩ := refreshWordTest_measurable_bound M S.moves S.markov_moves (hF z.leaf) (hb _) z.rightWord
  exact (S.wordOp_sub (.inflow a) ha hb' h h').symm

private theorem close_sum {α : Type*} (w : List α) (f : α → ℝ) (h : ∀ x ∈ w, f x < δ) :
    (w.map f).sum ≤ w.length * δ := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add_one]
    linarith [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Shared prefix letters have zero displacement in the G4.13 telescope. -/
theorem integral_abs_wordDifferenceTest_le (hrev : S.Reversible) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (hδ : 0 ≤ δ) (z : WordDifferenceIndex m k j δ) :
    (∫ x, |S.wordDifferenceTest F z x| ∂M.prior) ≤ 2*(wordDifferenceRadius M k δ)^2 := by
  let w := z.prefix.map (fun a => (true,a,a)) ++ z.body
  have ht := S.integral_abs_wordTest_param_sub_le hrev w Prod.fst Prod.snd (hF z.leaf) (hb _)
  simp only [w, List.map_append, List.map_map, Function.comp_def, sub_self, abs_zero,
    List.sum_append] at ht
  have hz : (z.prefix.map (fun _ => (0:ℝ))).sum = 0 := by simp
  rw [hz, zero_add] at ht
  have hκ : 0 ≤ (2:ℝ)^(M.T+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hs := close_sum z.body (fun q => |q.2.1.val-q.2.2.val|) z.close
  have hk : (z.body.length:ℝ) ≤ k := by exact_mod_cast z.hk
  have hr : (∫ x, |S.wordDifferenceTest F z x| ∂M.prior) ≤ (2^(M.T+1)-1)*(k:ℝ)*δ := by
    rw [mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right hk hδ)) hκ)
  unfold wordDifferenceRadius
  rcases le_total 1 (sqrt ((2^(M.T+1)-1)*(k:ℝ)*δ)) with h | h
  · rw [min_eq_left h, one_pow, mul_one]
    exact (integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
      (integrable_const (2:ℝ)) (ae_of_all _ (S.wordDifferenceTest_properties hF hb z).2)).trans_eq
        (by simp)
  · rw [min_eq_right h, Real.sq_sqrt (by positivity)]
    linarith [show 0 ≤ (2^(M.T+1)-1)*(k:ℝ)*δ by positivity]

/-- The G4.29 second moment uses the envelope two before normalization. -/
theorem lpNorm_wordDifferenceTest_le (hrev : S.Reversible) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (hδ : 0 ≤ δ) (z : WordDifferenceIndex m k j δ) :
    lpNorm (S.wordDifferenceTest F z) 2 M.prior ≤ 2*wordDifferenceRadius M k δ := by
  let g := S.wordDifferenceTest F z
  obtain ⟨hm,h⟩ := S.wordDifferenceTest_properties hF hb z
  have hi : Integrable g M.prior :=
    .of_bound hm.aestronglyMeasurable 2 (ae_of_all _ h)
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (by norm_num) (wordDifferenceRadius_nonneg M k δ))).mp
  rw [lpNorm_two_sq_eq_integral_sq _ hm]
  calc
    _ ≤ ∫ x, 2*|g x| ∂M.prior := integral_mono_of_nonneg
      (ae_of_all _ fun x => sq_nonneg _) (hi.abs.const_mul _) (ae_of_all _ fun x => by
        change (g x)^2 ≤ 2*|g x|
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _))
    _ = 2*∫ x, |g x| ∂M.prior := integral_const_mul _ _
    _ ≤ _ := by
      unfold g
      linarith only [S.integral_abs_wordDifferenceTest_le hrev hF hb hδ z]

end NestedSampling.RefreshSchedule
