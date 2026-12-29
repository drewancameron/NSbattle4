module

public import ParticleAdaptiveRemainder
public import HigherWordSourceMoments
public import ParticleAdaptiveSourceHigher

/-! # G4.16 for the interpolated source of an adaptive row

A finite chain between variable start and stop resolutions includes a
positive historical remainder even when those two resolutions coincide. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
open NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)
variable {H : ℝ} (E : S.Envelope H)

variable {S} in
def Envelope.localizedConstant (p : ℕ) : ℝ :=
  localizedChainConstant p E.sourceConstant E.constant (1+(2*H+1)*E.L)

variable {S} in
theorem Envelope.localizedConstant_nonneg (hH : 0 ≤ H) (p : ℕ) :
    0 ≤ E.localizedConstant p := by
  unfold Envelope.localizedConstant localizedChainConstant Envelope.constant
  have := E.sourceConstant_nonneg
  have := E.pos
  positivity

include E

section
variable {ι : Type*} {C : ℕ → Type*} {G : ι → Point d → ℝ}
variable [∀ k, Fintype (C k)] [∀ k, Nonempty (C k)]

/-- G4.16 before choosing the starting and stopping resolutions. The chain may
have no links. Even in that case the terminal positive residual is retained. -/
theorem finite_localized_source_chain [Nonempty ι] (A : SourceBrackets M G C)
    (n p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) (b L : ℕ) (hb : b ≤ L)
    (hG : ∀ i, Measurable (G i)) {σ : ℝ} (hσ : ∀ i, lpNorm (G i) 2 M.prior ≤ σ)
    (hSup : Measurable (fun ω => ⨆ i, supError H (S.interpolatedSource n (G i)) ω)) :
    let κ := E.sourceConstant
    let K := E.constant
    let BD := 1+(2*H+1)*E.L
    let X := fun ω => ⨆ i, supError H (S.interpolatedSource n (G i)) ω
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      localizedChainRaw n p (fun k => Fintype.card (C k)) κ K BD σ b L := by
  classical
  intro κ K BD X
  have hp₁ : 1 ≤ (p : ENNReal) := by exact_mod_cast hp
  let a := 1/(2:ℝ)^L
  let μ := runLaw M.toSamplerData n
  let lower (j : ℕ) (i : C j) := (A.bracket j i).lower
  let Z := S.interpolatedSource n
  let V := S.sourceTestMaximum n H (A.occupiedLower b)
  let U (j : ℕ) := S.sourceTestMaximum n H (A.link j)
  let W (i : C L) := fun x => (A.bracket L i).upper x - (A.bracket L i).lower x
  let R := S.sourceRemainderMaximum n E W a
  have hWm (i : C L) : Measurable (W i) := (A.bracket L i).measurable_upper.sub (A.bracket L i).measurable_lower
  have hWn (i : C L) : 0 ≤ W i := fun x => sub_nonneg.mpr ((A.bracket L i).ordered x)
  have hWb (i : C L) (x) : W i x ≤ 2 := by
    dsimp [W]
    linarith [(abs_le.mp ((A.bracket L i).bound_upper x)).2,(abs_le.mp ((A.bracket L i).bound_lower x)).1]
  have hWπ (i : C L) : (∫ x, W i x ∂M.prior) ≤ a := A.terminal_prior_mean L i
  have hF := A.occupiedLower_properties hG hσ b
  have hV := S.interpolatedSource_family_max_lp E n hH (A.occupiedLower b) (fun i => (hF i).1)
    (fun i => (hF i).2.1) (fun i => (hF i).2.2) p hp
  have hU (j : ℕ) := S.interpolatedSource_family_max_lp E n hH (A.link j)
    (fun i => (A.link_properties j i).1) (fun i => (A.link_properties j i).2.1)
    (fun i => (A.link_properties j i).2.2) p hp
  have hR := S.lpNorm_sourceRemainderMaximum_le_order E n p hp hH W hWm hWn hWb hWπ
  let Y := (V + ∑ j ∈ Finset.Ico b L, U j) + R
  have hSum : MemLp (∑ j ∈ Finset.Ico b L, U j) p μ := by
    exact memLp_finsetSum' (Finset.Ico b L) (f := U) fun j _ => (hU j).1
  have hY : MemLp Y p μ := (hV.1.add hSum).add hR.1
  have hpath (ω) (i : ι) (t : ClockInterval H) (k : ℕ) (hk : b ≤ k) :
      |Z (lower k (A.select k i)) ω t| ≤ V ω + ∑ j ∈ Finset.Ico b k, U j ω := by
    induction k, hk using Nat.le_induction with
    | base =>
      simpa only [lower, V, SourceBrackets.occupiedLower_selected, Finset.Ico_self, Finset.sum_empty, add_zero]
        using S.abs_le_sourceTestMaximum n (A.occupiedLower b) (A.select b i) ω t
    | succ k hk ih =>
      let p := (A.select (k+1) i, A.select k i)
      have hl := S.abs_le_sourceTestMaximum n (A.link k) p ω t
      rw [show A.link k p = lower (k+1) p.1 - lower k p.2 from A.link_selected k i,
        S.interpolatedSource_sub n (A.bracket _ _).measurable_lower (A.bracket _ _).measurable_lower
          (A.bracket _ _).bound_lower (A.bracket _ _).bound_lower] at hl
      change |Z (lower (k+1) _) ω t - Z (lower k _) ω t| ≤ U k ω at hl
      rw [Finset.sum_Ico_succ_top hk]
      exact (abs_le.mpr ⟨by linarith [(abs_le.mp ih).1,(abs_le.mp hl).1],
        by linarith [(abs_le.mp ih).2,(abs_le.mp hl).2]⟩)
  have hxy (ω) : ‖X ω‖ ≤ Y ω := by
    rw [Real.norm_of_nonneg (show 0 ≤ X ω from Real.iSup_nonneg fun i => Real.iSup_nonneg fun _ => abs_nonneg _)]
    let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
    apply ciSup_le
    intro i
    apply ciSup_le
    intro t
    let j := A.select L i
    have hc := A.covers L i
    have hgr := S.interpolatedSource_le_remainderMaximum n E hH W hWm hWb hWπ
      ((hG i).sub (A.bracket L j).measurable_lower)
      (g := G i - lower L j) (fun x => sub_nonneg.mpr ((hc x).1)) j
      (fun x => sub_le_sub_right (hc x).2 _) ω
    have hdiff := (S.abs_interpolatedSource_le_supError n (G i - lower L j) ω t).trans hgr
    rw [S.interpolatedSource_sub n (hG i) (A.bracket L j).measurable_lower
      ((A.bracket L j).bound_of_contains hc) (A.bracket L j).bound_lower] at hdiff
    change |Z (G i) ω t - Z (lower L (A.select L i)) ω t| ≤ R ω at hdiff
    simp only [Y,Pi.add_apply,Finset.sum_apply]
    change |Z (G i) ω t| ≤ V ω + (∑ j ∈ Finset.Ico b L, U j ω) + R ω
    have hp := hpath ω i t L hb
    apply abs_le.mpr
    exact ⟨by linarith [(abs_le.mp hp).1,(abs_le.mp hdiff).1],
      by linarith [(abs_le.mp hp).2,(abs_le.mp hdiff).2]⟩
  refine ⟨hY.mono' hSup.aestronglyMeasurable (ae_of_all _ hxy),(lpNorm_mono_real hY hxy).trans ?_⟩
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

/-- G4.16 on the scheduled row for any measurable source supremum. The class
radius is taken under the prior, including when the radius is zero. -/
theorem localized_source_rate {ι : Type*} [Nonempty ι] {C : ℕ → Type*}
    [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] {G : ι → Point d → ℝ}
    (A : SourceBrackets M G C) (n p : ℕ) (hp : 0 < p) (hH : 0 ≤ H)
    (hG : ∀ i, Measurable (G i)) {σ v : ℝ} (hσ : ∀ i, lpNorm (G i) 2 M.prior ≤ σ)
    (hσ₁ : σ ≤ 1) (hv : 1 ≤ v) (hlog : ∀ j, log (Fintype.card (C j):ℝ) ≤ v*((j:ℝ)+1))
    (hSup : Measurable (fun ω => ⨆ i, supError H (S.interpolatedSource n (G i)) ω)) :
    let X := fun ω => ⨆ i, supError H (S.interpolatedSource n (G i)) ω
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      E.localizedConstant p * (sqrt v * sourcePsi σ + v * sourceRho n) := by
  obtain ⟨hm, hb⟩ := S.finite_localized_source_chain E A n p hp hH _ _ (localizedChainStart_le n σ) hG hσ hSup
  have := E.pos
  exact ⟨hm,hb.trans (localizedChainRaw_le n p _ hv (E.sourceConstant_nonneg)
    (exp_nonneg _) (by positivity) (lpNorm_nonneg.trans (hσ (Classical.arbitrary ι))) hσ₁
    (fun _ => Fintype.card_pos) hlog)⟩

/-- G4.16 under the written countable everywhere pointwise determination hypothesis. -/
theorem localized_source_moment {ι q : Type*} [Nonempty ι] [Nonempty q] [Countable q]
    {C : ℕ → Type*} [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
    {G : ι → Point d → ℝ} (A : SourceBrackets M G C)
    (n p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) (hG : ∀ i, Measurable (G i))
    {σ v : ℝ} (hσ : ∀ i, lpNorm (G i) 2 M.prior ≤ σ) (hσ₁ : σ ≤ 1)
    (hv : 1 ≤ v) (hlog : ∀ j, log (Fintype.card (C j):ℝ) ≤ v*((j:ℝ)+1))
    (r : q → ι) (happrox : ∀ i, ∃ u : ℕ → q, ∀ x,
      Tendsto (fun j => G (r (u j)) x) atTop (𝓝 (G i x))) :
    let X := fun ω => ⨆ i, supError H (S.interpolatedSource n (G i)) ω
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      E.localizedConstant p * (sqrt v * sourcePsi σ + v * sourceRho n) :=
  S.localized_source_rate E A n p hp hH hG hσ hσ₁ hv hlog
    (S.measurable_sourceSup_of_pointwise n hH hG
      (fun i => (A.bracket 0 (A.select 0 i)).bound_of_contains (A.covers 0 i)) r happrox)

end ParticleReview.AdaptiveRule
