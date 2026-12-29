module

public import ParticleBatchRemainder
public import HigherWordSourceMoments
public import ParticleBatchSourceMoment

/-! # G4.16 for the source over completed batches

A finite chain between variable start and stop resolutions includes a
positive historical remainder even when those two resolutions coincide. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
variable (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)

private def testMaximum {β : Type*} [Fintype β] [Nonempty β]
    (n : ℕ) (H : ℝ) (f : β → Point d → ℝ) (ω : Noise M n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => sourceMaximum S n H (f i) ω)

private theorem le_testMaximum {β : Type*} [Fintype β] [Nonempty β]
    (n : ℕ) {H : ℝ} (f : β → Point d → ℝ) (i : β)
    (ω : Noise M n) (t : ℕ) (ht : t ≤ ⌈population (n+1)*H⌉₊) :
    |sourceNumerator S n (f i) t ω| / sqrt (population (n+1)) ≤ testMaximum S n H f ω :=
  (sourceNumerator_le_sourceMaximum S n (f i) ω ht).trans
    (Finset.le_sup' (fun j => sourceMaximum S n H (f j) ω) (Finset.mem_univ i))

private theorem add_error {x y a b N : ℝ} (hx : |x| / sqrt N ≤ a)
    (hy : |y - x| / sqrt N ≤ b) : |y| / sqrt N ≤ a + b := by
  refine le_trans ?_ (add_le_add hx hy)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by simpa using abs_add_le x (y-x)) (sqrt_nonneg _)

def chainConstant (M : Model d) (H : ℝ) (p : ℕ) :=
  localizedChainConstant p (sourceConstant M H) (historyConcentrationConstant M (6*(H+1)))
    (1+(6*H+2)*2^M.T)

theorem chainConstant_nonneg (M : Model d) {H : ℝ} (hH : 0 ≤ H) (p : ℕ) :
    0 ≤ chainConstant M H p := by
  unfold chainConstant localizedChainConstant historyConcentrationConstant
  have := sourceConstant_nonneg M H
  positivity

include hInv

section
variable {ι : Type*} {C : ℕ → Type*} {G : ι → Point d → ℝ}
variable [∀ k, Fintype (C k)] [∀ k, Nonempty (C k)]

/-- G4.16 before choosing the starting and stopping resolutions. The chain may
have no links. Even in that case the terminal positive residual is retained. -/
theorem finite_localized_source_chain [Nonempty ι] (A : SourceBrackets M G C)
    (n p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) (b L : ℕ) (hb : b ≤ L)
    (hG : ∀ i, Measurable (G i)) {σ : ℝ} (hσ : ∀ i, lpNorm (G i) 2 M.prior ≤ σ) :
    let κ := sourceConstant M H
    let K := historyConcentrationConstant M (6*(H+1))
    let BD := 1+(6*H+2)*2^M.T
    ∃ Y : Noise M n → ℝ, 0 ≤ Y ∧ MemLp Y p (runLaw M n) ∧ lpNorm Y p (runLaw M n) ≤
      localizedChainRaw (n+1) p (fun k => Fintype.card (C k)) κ K BD σ b L ∧
        ∀ ω i, sourceMaximum S n H (G i) ω ≤ Y ω := by
  classical
  intro κ K BD
  have hp₁ : 1 ≤ (p : ENNReal) := by exact_mod_cast hp
  let a := 1/(2:ℝ)^L
  let μ := runLaw M n
  let E (j : ℕ) (i : C j) := (A.bracket j i).lower
  let V := testMaximum S n H (A.occupiedLower b)
  let U (j : ℕ) := testMaximum S n H (A.link j)
  let W (i : C L) := fun x => (A.bracket L i).upper x - (A.bracket L i).lower x
  let R := sourceRemainderMaximum S n H W a
  have hWm (i : C L) : Measurable (W i) := (A.bracket L i).measurable_upper.sub (A.bracket L i).measurable_lower
  have hWn (i : C L) : 0 ≤ W i := fun x => sub_nonneg.mpr ((A.bracket L i).ordered x)
  have hWb (i : C L) (x) : W i x ≤ 2 := by
    dsimp [W]
    linarith [(abs_le.mp ((A.bracket L i).bound_upper x)).2,(abs_le.mp ((A.bracket L i).bound_lower x)).1]
  have hWπ (i : C L) : (∫ x, W i x ∂M.prior) ≤ a := A.terminal_prior_mean L i
  have hF := A.occupiedLower_properties hG hσ b
  have hV := sourceMaximum_family_max_lp S hInv n hH (A.occupiedLower b) (fun i => (hF i).1)
    (fun i => (hF i).2.1) (fun i => (hF i).2.2) p hp
  have hU (j : ℕ) := sourceMaximum_family_max_lp S hInv n hH (A.link j)
    (fun i => (A.link_properties j i).1) (fun i => (A.link_properties j i).2.1)
    (fun i => (A.link_properties j i).2.2) p hp
  have hR := lpNorm_sourceRemainderMaximum_le_order S hInv n p hp hH W hWm hWn hWb hWπ
  let Y := (V + ∑ j ∈ Finset.Ico b L, U j) + R
  have hSum : MemLp (∑ j ∈ Finset.Ico b L, U j) p μ := by
    exact memLp_finsetSum' (Finset.Ico b L) (f := U) fun j _ => (hU j).1
  have hY : MemLp Y p μ := (hV.1.add hSum).add hR.1
  have hpath (ω) (i : ι) (t : ℕ) (ht : t ≤ ⌈population (n+1)*H⌉₊) (k : ℕ) (hk : b ≤ k) :
      |sourceNumerator S n (E k (A.select k i)) t ω| / sqrt (population (n+1)) ≤ V ω + ∑ j ∈ Finset.Ico b k, U j ω := by
    induction k, hk using Nat.le_induction with
    | base =>
      simpa only [E, V, SourceBrackets.occupiedLower_selected, Finset.Ico_self, Finset.sum_empty, add_zero]
        using le_testMaximum S n (A.occupiedLower b) (A.select b i) ω t ht
    | succ k hk ih =>
      let p := (A.select (k+1) i, A.select k i)
      have hl := le_testMaximum S n (A.link k) p ω t ht
      rw [show A.link k p = E (k+1) p.1 - E k p.2 from A.link_selected k i,
        sourceNumerator_sub S n (A.bracket _ _).measurable_lower (A.bracket _ _).measurable_lower
          (A.bracket _ _).bound_lower (A.bracket _ _).bound_lower] at hl
      rw [Finset.sum_Ico_succ_top hk, ← add_assoc]
      exact add_error ih hl
  have hxy (ω) (i : ι) : sourceMaximum S n H (G i) ω ≤ Y ω := by
    apply sourceMaximum_le
    intro t ht
    let j := A.select L i
    have hc := A.covers L i
    have hdiff := source_le_remainderMaximum S n hH W hWm hWb hWπ
      ((hG i).sub (A.bracket L j).measurable_lower)
      (g := G i - E L j) (fun x => sub_nonneg.mpr ((hc x).1)) j
      (fun x => sub_le_sub_right (hc x).2 _) ω t ht
    rw [sourceNumerator_sub S n (hG i) (A.bracket L j).measurable_lower
      ((A.bracket L j).bound_of_contains hc) (A.bracket L j).bound_lower] at hdiff
    simp only [Y,Pi.add_apply,Finset.sum_apply]
    exact add_error (hpath ω i t ht L hb) hdiff
  have hYn : 0 ≤ Y := fun ω => (sourceMaximum_nonneg S n H _ ω).trans
    (hxy ω (Classical.arbitrary ι))
  refine ⟨Y,hYn,hY,?_,hxy⟩
  calc
    _ ≤ lpNorm V p μ + ∑ j ∈ Finset.Ico b L, lpNorm (U j) p μ + lpNorm R p μ :=
      (lpNorm_add_le (hV.1.add hSum) hp₁).trans (add_le_add_left
        ((lpNorm_add_le hV.1 hp₁).trans (add_le_add_right
          (lpNorm_sum_le (fun j _ => (hU j).1) hp₁) _)) _)
    _ ≤ _ := by
      unfold localizedChainRaw
      apply add_le_add _ hR.2
      apply add_le_add
      · simpa only [one_mul] using! hV.2
      · apply Finset.sum_le_sum
        intro j _
        simpa only [Fintype.card_prod,Nat.cast_mul,mul_assoc] using! (hU j).2

end

/-- G4.16 with an Lᵖ majorant for the whole class. No measurability
of the class supremum is needed, even for an uncountable index set. -/
theorem localized_source_rate {ι : Type*} [Nonempty ι] {C : ℕ → Type*}
    [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] {G : ι → Point d → ℝ}
    (A : SourceBrackets M G C) (n p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H)
    (hG : ∀ i, Measurable (G i)) {σ v : ℝ} (hσ : ∀ i, lpNorm (G i) 2 M.prior ≤ σ)
    (hσ₁ : σ ≤ 1) (hv : 1 ≤ v) (hlog : ∀ j, log (Fintype.card (C j):ℝ) ≤ v*((j:ℝ)+1)) :
    ∃ Y : Noise M n → ℝ, 0 ≤ Y ∧ MemLp Y p (runLaw M n) ∧ lpNorm Y p (runLaw M n) ≤
      chainConstant M H p * (sqrt v * sourcePsi σ + v * sourceRho (n+1)) ∧
        ∀ ω i, sourceMaximum S n H (G i) ω ≤ Y ω := by
  obtain ⟨Y,hn,hm,hb,hy⟩ := finite_localized_source_chain S hInv A n p hp hH _ _
    (localizedChainStart_le (n+1) σ) hG hσ
  exact ⟨Y,hn,hm,hb.trans (localizedChainRaw_le (n+1) p _ hv (sourceConstant_nonneg M H)
    (exp_nonneg _) (by positivity) (lpNorm_nonneg.trans (hσ (Classical.arbitrary ι))) hσ₁
    (fun _ => Fintype.card_pos) hlog),hy⟩

end ParticleReview.Batch
