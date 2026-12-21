module

public import RefreshWalk
public import RefreshTests
public import RefreshBalance
public import RefreshCutoff
public import WordBracketEntropy
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! # Mixed letters for an ordered schedule (G3.18, G3.26, G4.10–11)

The simulation at a deterministic seed gives Jensen's inequality pointwise.
Prior invariance bounds the prior second moment via the common envelope.
Reversibility gives the sharper contraction via restricted stationarity.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem integrable_walk_test (a : ℝ) (x : Point d) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B) :
    Integrable (fun w => f (S.walk a x w))
      (Measure.pi (fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw)) :=
  .of_bound (hf.comp (S.measurable_walk measurable_const measurable_const
    measurable_id)).aestronglyMeasurable B (ae_of_all _ fun _ => hb _)

theorem wordOp_sub (op : WordOp) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |g x| ≤ C) :
    refreshWordTest M S.moves (fun x => f x - g x) [op] =
      fun x => refreshWordTest M S.moves f [op] x - refreshWordTest M S.moves g [op] x := by
  funext x
  cases op with
  | cut a => by_cases h : M.mass x < a <;> simp [refreshWordTest, cutTest, h]
  | inflow a =>
    have hsub (y) : |f y - g y| ≤ B+C := (abs_sub ..).trans (add_le_add (hB y) (hC y))
    by_cases h : M.mass x < a <;> simp [refreshWordTest, cutTest, h]
    rw [← S.integral_walk a x (fun y => f y - g y) (hf.sub hg) hsub, ← S.integral_walk a x _ hf hB,
      ← S.integral_walk a x _ hg hC, integral_sub (S.integrable_walk_test a x hf hB)
        (S.integrable_walk_test a x hg hC)]

theorem wordOp_mono (op : WordOp) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |g x| ≤ C) (hfg : f ≤ g) :
    refreshWordTest M S.moves f [op] ≤ refreshWordTest M S.moves g [op] := by
  intro x
  cases op with
  | cut a => by_cases h : M.mass x < a <;> simp [refreshWordTest, cutTest, h, hfg x]
  | inflow a =>
    by_cases h : M.mass x < a <;> simp [refreshWordTest, cutTest, h]
    rw [← S.integral_walk a x _ hf hB, ← S.integral_walk a x _ hg hC]
    exact integral_mono (S.integrable_walk_test a x hf hB) (S.integrable_walk_test a x hg hC)
      (fun _ => hfg _)

theorem wordOp_jensen (op : WordOp) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hc : Continuous φ) (h0 : φ 0 = 0) {D : ℝ} (hD : ∀ t, |t| ≤ B → |φ t| ≤ D)
    (x : Point d) :
    φ (refreshWordTest M S.moves f [op] x) ≤ refreshWordTest M S.moves (fun y => φ (f y)) [op] x := by
  cases op with
  | cut a => by_cases h : M.mass x < a <;> simp [refreshWordTest, cutTest, h, h0]
  | inflow a =>
    by_cases h : M.mass x < a <;> simp [refreshWordTest, cutTest, h, h0]
    have hm := hc.measurable.comp hf
    have hb (y) := hD _ (hB y)
    rw [← S.integral_walk a x _ hf hB, ← S.integral_walk a x (fun y => φ (f y)) hm hb]
    exact hφ.map_integral_le hc.continuousOn isClosed_univ (ae_of_all _ (fun _ => mem_univ _))
      (S.integrable_walk_test a x hf hB) (S.integrable_walk_test a x hm hb)

private theorem integral_wordOp_le (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (op : WordOp) {f : Point d → ℝ} (hf : Measurable f) (hn : 0 ≤ f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ x, refreshWordTest M S.moves f [op] x ∂M.prior) ≤ 2^M.T * ∫ x, f x ∂M.prior := by
  have hpos : 0 ≤ ∫ x, f x ∂M.prior := integral_nonneg hn
  have hi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hm := refreshWordTest_measurable_bound M S.moves S.markov_moves hf hB [op]
  have hj : Integrable (refreshWordTest M S.moves f [op]) M.prior :=
    .of_bound hm.1.aestronglyMeasurable _ (ae_of_all _ hm.2)
  cases op with
  | cut a =>
    refine (integral_mono hj hi ?_).trans (le_mul_of_one_le_left hpos (one_le_pow₀ (by norm_num)))
    intro x
    by_cases h : M.mass x < a <;> simp [refreshWordTest,cutTest,h,show 0 ≤ f x from hn x]
  | inflow a =>
    obtain ⟨hm,hp,hb⟩ := refreshEnvelope_properties S.moves S.markov_moves hf hn hB
    have he := integral_refreshEnvelope M S.moves S.markov_moves hInv hf hn hB
    rw [S.length_moves] at he
    refine (integral_mono hj (.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)) ?_).trans_eq he
    intro x
    change cutTest M a (refreshProduct M S.moves a f) x ≤ _
    unfold cutTest
    split
    · exact (refreshProduct_le_envelope M S.moves S.markov_moves a hf hn hB).2 x
    · exact hp x

theorem integral_wordOp_eq_restrict (hrev : S.Reversible) (op : WordOp)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ x, refreshWordTest M S.moves f [op] x ∂M.prior) =
      ∫ x in {x | M.mass x < op.cutoff}, f x ∂M.prior := by
  have hcut (a : ℝ) (g : Point d → ℝ) :
      (∫ x, cutTest M a g x ∂M.prior) = ∫ x in {x | M.mass x < a}, g x ∂M.prior :=
    integral_indicator (measurableSet_lt M.measurable_mass measurable_const)
  cases op with
  | cut a => exact hcut a f
  | inflow a =>
    exact (hcut a _).trans (setIntegral_refreshProduct M S.moves S.markov_moves
      (S.reversible_moves hrev) a hf hB)

private theorem integral_wordOp_convex_le (op : WordOp) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ univ φ) (hc : Continuous φ) (h0 : φ 0 = 0)
    {D : ℝ} (hD : ∀ t, |t| ≤ B → |φ t| ≤ D) :
    (∫ x, φ (refreshWordTest M S.moves f [op] x) ∂M.prior) ≤
      ∫ x, refreshWordTest M S.moves (fun y => φ (f y)) [op] x ∂M.prior := by
  have hF := refreshWordTest_measurable_bound M S.moves S.markov_moves hf hB [op]
  have hG := refreshWordTest_measurable_bound M S.moves S.markov_moves
    (hc.measurable.comp hf) (fun y => hD _ (hB y)) [op]
  exact integral_mono
    (.of_bound (hc.measurable.comp hF.1).aestronglyMeasurable D (ae_of_all _ fun x => hD _ (hF.2 x)))
    (.of_bound hG.1.aestronglyMeasurable D (ae_of_all _ hG.2)) (S.wordOp_jensen op hf hB hφ hc h0 hD)

theorem integral_abs_wordOp_le (hrev : S.Reversible) (op : WordOp) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ x, |refreshWordTest M S.moves f [op] x| ∂M.prior) ≤ ∫ x, |f x| ∂M.prior := by
  have hφ : ConvexOn ℝ univ (abs : ℝ → ℝ) := convexOn_norm convex_univ
  have hb (x) := (abs_abs _).trans_le (hB x)
  refine (S.integral_wordOp_convex_le op hf hB hφ continuous_abs abs_zero
    (fun t ht => (abs_abs t).trans_le ht)).trans ?_
  have hm : Measurable (fun x => |f x|) := continuous_abs.measurable.comp hf
  rw [S.integral_wordOp_eq_restrict hrev op hm hb]
  exact setIntegral_le_integral (.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb))
    (ae_of_all _ fun _ => abs_nonneg _)

private theorem integral_sq_wordOp_le (op : WordOp) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (lpNorm (refreshWordTest M S.moves f [op]) 2 M.prior)^2 ≤
      ∫ x, refreshWordTest M S.moves (fun y => f y ^ 2) [op] x ∂M.prior := by
  rw [lpNorm_two_sq_eq_integral_sq _ (refreshWordTest_measurable_bound M S.moves S.markov_moves hf hB [op]).1]
  exact S.integral_wordOp_convex_le op hf hB (Even.convexOn_pow (by decide : Even 2))
    (continuous_pow 2) (by norm_num) (D := B^2) (fun t ht => by
      rw [abs_of_nonneg (sq_nonneg t), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg t) ht 2)

private theorem sq_bound {f : Point d → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (x) :
    |f x ^ 2| ≤ B ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2

/-- The G3.18 factor suffices for either kind of letter under prior invariance. -/
theorem lpNorm_wordOp_le_invariant (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (op : WordOp) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    lpNorm (refreshWordTest M S.moves f [op]) 2 M.prior ≤ inflowBracketBase M * lpNorm f 2 M.prior := by
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), lpNorm_two_sq_eq_integral_sq _ hf]
  exact (S.integral_sq_wordOp_le op hf hB).trans
    (S.integral_wordOp_le hInv op (hf.pow_const 2) (fun x => sq_nonneg _) (sq_bound hB))

/-- G4.10 for the ordered product of prior-reversible moves. -/
theorem lpNorm_wordOp_le (hrev : S.Reversible) (op : WordOp)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    lpNorm (refreshWordTest M S.moves f [op]) 2 M.prior ≤ lpNorm f 2 M.prior := by
  apply (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mp
  refine (S.integral_sq_wordOp_le op hf hB).trans ?_
  rw [S.integral_wordOp_eq_restrict hrev op (hf.pow_const 2) (sq_bound hB),
    lpNorm_two_sq_eq_integral_sq _ hf]
  exact setIntegral_le_integral
    (.of_bound (hf.pow_const 2).aestronglyMeasurable _ (ae_of_all _ (sq_bound hB)))
    (ae_of_all _ fun _ => sq_nonneg _)

/-- The same cell controls the outer strict cut and all attempts, including
when the compared parameters coincide with cell endpoints. -/
theorem abs_wordLetter_sub_le (inflow : Bool) {l u : ℝ}
    {a b : Icc (0:ℝ) 1} (ha : a.val ∈ Icc l u) (hb : b.val ∈ Icc l u)
    {f : Point d → ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ 1) (x : Point d) :
    |refreshWordTest M S.moves f [wordLetter inflow a] x -
      refreshWordTest M S.moves f [wordLetter inflow b] x| ≤
        refreshCutoffEnvelope M S.moves l u x := by
  cases inflow
  · have hs : (M.mass ⁻¹' Ico l u).indicator (1 : Point d → ℝ) x ≤
        refreshCutoffEnvelope M S.moves l u x := by
      have h := abs_refreshProduct_sub_le M S.moves S.markov_moves ha hb hf hB x
      unfold refreshCutoffEnvelope
      linarith [(abs_nonneg _).trans h]
    have h := abs_cutTest_refreshProduct_sub_le M [] (by simp) ha hb hf hB x
    refine h.trans (le_trans ?_ hs)
    simp only [refreshCutoffEnvelope,refreshEnvelope,List.foldr_nil]
    linarith
  · exact abs_cutTest_refreshProduct_sub_le M S.moves S.markov_moves ha hb hf hB x

end NestedSampling.RefreshSchedule
