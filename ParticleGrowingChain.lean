module

public import ParticleGrowingRemainder
public import HigherWordSourceMoments
public import ParticleGrowingSourceMoment

/-! # G4.16 for the source over completed batches

A finite chain between variable start and stop resolutions includes a
positive historical remainder even when those two resolutions coincide. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)
variable (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)

private def testMaximum {β : Type*} [Fintype β] [Nonempty β]
    (k : Width n) (H : ℝ) (f : β → Point d → ℝ) (ω : Noise M k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => sourceMaximum S k H (f i) ω)

private theorem le_testMaximum {β : Type*} [Fintype β] [Nonempty β]
    (k : Width n) {H : ℝ} (f : β → Point d → ℝ) (i : β)
    (ω : Noise M k) (t : ℕ) (ht : t ≤ ⌈H / fraction k⌉₊) :
    |sourceNumerator S k (f i) t ω| / sqrt (population n) ≤ testMaximum S k H f ω :=
  (sourceNumerator_le_sourceMaximum S k (f i) ω ht).trans
    (Finset.le_sup' (fun l => sourceMaximum S k H (f l) ω) (Finset.mem_univ i))

private theorem add_error {x y a b N : ℝ} (hx : |x| / sqrt N ≤ a)
    (hy : |y - x| / sqrt N ≤ b) : |y| / sqrt N ≤ a + b := by
  refine le_trans ?_ (add_le_add hx hy)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by simpa using abs_add_le x (y-x)) (sqrt_nonneg _)

/-- Constant in the localized source bound, uniform over fractions at most half. -/
def chainConstant (M : Model d) (H : ℝ) (p : ℕ) :=
  localizedChainConstant p (sourceConstant M H) (historyConcentrationConstant M H)
    (1+(2*H+1)*2^M.T)

theorem chainConstant_nonneg (M : Model d) {H : ℝ} (hH : 0 ≤ H) (p : ℕ) :
    0 ≤ chainConstant M H p := by
  unfold chainConstant localizedChainConstant historyConcentrationConstant
  have := sourceConstant_nonneg M H
  positivity

include hInv

section
variable {ι : Type*} {C : ℕ → Type*} {G : ι → Point d → ℝ}
variable [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]

/-- G4.16 before choosing the starting and stopping resolutions. The chain may
have no links. Even in that case the terminal positive residual is retained. -/
theorem finite_localized_source_chain [Nonempty ι] (A : SourceBrackets M G C)
    (k : Width n) (hk : fraction k ≤ 1/2) (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) (b L : ℕ) (hb : b ≤ L)
    (hG : ∀ i, Measurable (G i)) {σ : ℝ} (hσ : ∀ i, lpNorm (G i) 2 M.prior ≤ σ) :
    let κ := sourceConstant M H
    let K := historyConcentrationConstant M H
    let BD := 1+(2*H+1)*2^M.T
    ∃ Y : Noise M k → ℝ, 0 ≤ Y ∧ MemLp Y p (runLaw M k) ∧ lpNorm Y p (runLaw M k) ≤
      localizedChainRaw n p (fun j => Fintype.card (C j)) κ K BD σ b L ∧
        ∀ ω i, sourceMaximum S k H (G i) ω ≤ Y ω := by
  classical
  intro κ K BD
  have hp₁ : 1 ≤ (p : ENNReal) := by exact_mod_cast hp
  let a := 1/(2:ℝ)^L
  let μ := runLaw M k
  let E (l : ℕ) (i : C l) := (A.bracket l i).lower
  let V := testMaximum S k H (A.occupiedLower b)
  let U (l : ℕ) := testMaximum S k H (A.link l)
  let W (i : C L) := fun x => (A.bracket L i).upper x - (A.bracket L i).lower x
  let R := sourceRemainderMaximum S k H W a
  have hWm (i : C L) : Measurable (W i) := (A.bracket L i).measurable_upper.sub (A.bracket L i).measurable_lower
  have hWn (i : C L) : 0 ≤ W i := fun x => sub_nonneg.mpr ((A.bracket L i).ordered x)
  have hWb (i : C L) (x) : W i x ≤ 2 := by
    dsimp [W]
    linarith [(abs_le.mp ((A.bracket L i).bound_upper x)).2,(abs_le.mp ((A.bracket L i).bound_lower x)).1]
  have hWπ (i : C L) : (∫ x, W i x ∂M.prior) ≤ a := A.terminal_prior_mean L i
  have hF := A.occupiedLower_properties hG hσ b
  have hV := sourceMaximum_family_max_lp S hInv k hk hH (A.occupiedLower b) (fun i => (hF i).1)
    (fun i => (hF i).2.1) (fun i => (hF i).2.2) p hp
  have hU (l : ℕ) := sourceMaximum_family_max_lp S hInv k hk hH (A.link l)
    (fun i => (A.link_properties l i).1) (fun i => (A.link_properties l i).2.1)
    (fun i => (A.link_properties l i).2.2) p hp
  have hR := lpNorm_sourceRemainderMaximum_le_order S hInv k hk p hp hH W hWm hWn hWb hWπ
  let Y := (V + ∑ l ∈ Finset.Ico b L, U l) + R
  have hSum : MemLp (∑ l ∈ Finset.Ico b L, U l) p μ := by
    exact memLp_finsetSum' (Finset.Ico b L) (f := U) fun l _ => (hU l).1
  have hY : MemLp Y p μ := (hV.1.add hSum).add hR.1
  have hpath (ω) (i : ι) (t : ℕ) (ht : t ≤ ⌈H / fraction k⌉₊) (j : ℕ) (hbj : b ≤ j) :
      |sourceNumerator S k (E j (A.select j i)) t ω| / sqrt (population n) ≤ V ω + ∑ l ∈ Finset.Ico b j, U l ω := by
    induction j, hbj using Nat.le_induction with
    | base =>
      simpa only [E, V, SourceBrackets.occupiedLower_selected, Finset.Ico_self, Finset.sum_empty, add_zero]
        using le_testMaximum S k (A.occupiedLower b) (A.select b i) ω t ht
    | succ j hbj ih =>
      let p := (A.select (j+1) i, A.select j i)
      have hl := le_testMaximum S k (A.link j) p ω t ht
      rw [show A.link j p = E (j+1) p.1 - E j p.2 from A.link_selected j i,
        sourceNumerator_sub S k (A.bracket _ _).measurable_lower (A.bracket _ _).measurable_lower
          (A.bracket _ _).bound_lower (A.bracket _ _).bound_lower] at hl
      rw [Finset.sum_Ico_succ_top hbj, ← add_assoc]
      exact add_error ih hl
  have hxy (ω) (i : ι) : sourceMaximum S k H (G i) ω ≤ Y ω := by
    apply sourceMaximum_le
    intro t ht
    let l := A.select L i
    have hc := A.covers L i
    have hdiff := source_le_remainderMaximum S k hk hH W hWm hWb hWπ
      ((hG i).sub (A.bracket L l).measurable_lower)
      (g := G i - E L l) (fun x => sub_nonneg.mpr ((hc x).1)) l
      (fun x => sub_le_sub_right (hc x).2 _) ω t ht
    rw [sourceNumerator_sub S k (hG i) (A.bracket L l).measurable_lower
      ((A.bracket L l).bound_of_contains hc) (A.bracket L l).bound_lower] at hdiff
    simp only [Y,Pi.add_apply,Finset.sum_apply]
    exact add_error (hpath ω i t ht L hb) hdiff
  have hYn : 0 ≤ Y := fun ω => (sourceMaximum_nonneg S k H _ ω).trans
    (hxy ω (Classical.arbitrary ι))
  refine ⟨Y,hYn,hY,?_,hxy⟩
  calc
    _ ≤ lpNorm V p μ + ∑ l ∈ Finset.Ico b L, lpNorm (U l) p μ + lpNorm R p μ :=
      (lpNorm_add_le (hV.1.add hSum) hp₁).trans (add_le_add_left
        ((lpNorm_add_le hV.1 hp₁).trans (add_le_add_right
          (lpNorm_sum_le (fun l _ => (hU l).1) hp₁) _)) _)
    _ ≤ _ := by
      unfold localizedChainRaw
      apply add_le_add _ hR.2
      apply add_le_add
      · simpa only [one_mul] using! hV.2
      · apply Finset.sum_le_sum
        intro l _
        simpa only [Fintype.card_prod,Nat.cast_mul,mul_assoc] using! (hU l).2

end

/-- G4.16 with an Lᵖ majorant for the whole class. No measurability
of the class supremum is needed, even for an uncountable index set. -/
theorem localized_source_rate {ι : Type*} [Nonempty ι] {C : ℕ → Type*}
    [∀ l, Fintype (C l)] [∀ l, Nonempty (C l)] {G : ι → Point d → ℝ}
    (A : SourceBrackets M G C) (k : Width n) (hk : fraction k ≤ 1/2) (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H)
    (hG : ∀ i, Measurable (G i)) {σ v : ℝ} (hσ : ∀ i, lpNorm (G i) 2 M.prior ≤ σ)
    (hσ₁ : σ ≤ 1) (hv : 1 ≤ v) (hlog : ∀ l, log (Fintype.card (C l):ℝ) ≤ v*((l:ℝ)+1)) :
    ∃ Y : Noise M k → ℝ, 0 ≤ Y ∧ MemLp Y p (runLaw M k) ∧ lpNorm Y p (runLaw M k) ≤
      chainConstant M H p * (sqrt v * sourcePsi σ + v * sourceRho n) ∧
        ∀ ω i, sourceMaximum S k H (G i) ω ≤ Y ω := by
  obtain ⟨Y,hn,hm,hb,hy⟩ := finite_localized_source_chain S hInv A k hk p hp hH _ _
    (localizedChainStart_le n σ) hG hσ
  exact ⟨Y,hn,hm,hb.trans (localizedChainRaw_le n p _ hv (sourceConstant_nonneg M H)
    (exp_nonneg _) (by positivity) (lpNorm_nonneg.trans (hσ (Classical.arbitrary ι))) hσ₁
    (fun _ => Fintype.card_pos) hlog),hy⟩

end ParticleReview.Growing
