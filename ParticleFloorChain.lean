module

public import ParticleFloorStride
public import ParticleFloorFamilyBounds
public import ParticleAdaptiveLocalizedSource

/-! # Chaining under a fractional prior-norm estimate

Subsample before chaining. The first level uses boundedness alone.
Retain the historical residual at the terminal level, even for an empty chain. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)
    {H θ : ℝ} {p : ℕ} (E : S.FloorFamilyBounds H θ p)
    {ι : Type} {C : ℕ → Type} {G : ι → Point d → ℝ}
    [∀ k, Fintype (C k)] [∀ k, Nonempty (C k)]

private theorem floor_terminal_cost (n L : ℕ) {s : ℕ} (hθ : 1 ≤ (s:ℝ)*θ) (hp : 0 < p)
    (hK : 0 ≤ E.K) (c : ℕ) (hc : 0 < c) :
    let N := population n
    let a := 1/(2:ℝ)^L
    sqrt N * (E.K * ((1/((2:ℝ)^L)^s)^θ + (log (3*(c:ℝ))+p)/N)) ≤
      sqrt N * (2*(2*E.K)*1*a + 2*(2*E.K)*1/N*(log (c:ℝ)+p)+a) := by
  intro N a
  have hN : 0 < N := by unfold N population; positivity
  have hh := floor_stride_pow hθ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := L))
  have hl : 0 ≤ log (c:ℝ) := log_nonneg (by exact_mod_cast hc)
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have ha : 0 ≤ a := by unfold a; positivity
  have h : log (3*(c:ℝ))+p ≤ 4*(log (c:ℝ)+p) := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg N)
  refine (mul_le_mul_of_nonneg_left
    (add_le_add hh (div_le_div_of_nonneg_right h hN.le)) hK).trans ?_
  change E.K * (a + _ / N) ≤ _
  rw [mul_add,show E.K * (4 * (log (c:ℝ) + p) / N) = 2*(2*E.K)*1/N*(log (c:ℝ)+p) by ring]
  linarith [mul_nonneg hK ha]

theorem floor_source_chain [Nonempty ι] (A₀ : SourceBrackets M G C)
    (n : ℕ) (hp : 0 < p) (hH : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s) (hθ : 1 ≤ (s:ℝ)*θ)
    (L : ℕ) (hG : ∀ i, Measurable (G i)) (hσ : ∀ i, lpNorm (G i) 2 M.prior ≤ 1)
    (hSup : Measurable (fun ω => ⨆ i, supError H (S.interpolatedSource n (G i)) ω)) :
    let X := fun ω => ⨆ i, supError H (S.interpolatedSource n (G i)) ω
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      localizedChainRaw n p (fun k => Fintype.card (C ((k+1)*s))) E.K (2*E.K) 1 1 0 L := by
  classical
  intro X
  let A := floorStride A₀ hs
  let D := fun j : ℕ => C ((j+1)*s)
  let b : ℕ := 0
  have hb : b ≤ L := Nat.zero_le _
  have hp₁ : 1 ≤ (p : ENNReal) := by exact_mod_cast hp
  let a := 1 / ((2:ℝ)^L)^s
  let μ := runLaw M.toSamplerData n
  let lower (j : ℕ) (i : D j) := (A.bracket j i).lower
  let Z := S.interpolatedSource n
  let V := S.sourceTestMaximum n H (A.occupiedLower b)
  let U (j : ℕ) := S.sourceTestMaximum n H (A.link j)
  let W (i : D L) := fun x => (A.bracket L i).upper x - (A.bracket L i).lower x
  have hWm (i : D L) : Measurable (W i) := (A.bracket L i).measurable_upper.sub (A.bracket L i).measurable_lower
  have hWn (i : D L) : 0 ≤ W i := fun x => sub_nonneg.mpr ((A.bracket L i).ordered x)
  have hWb (i : D L) (x) : W i x ≤ 2 := by
    dsimp [W]
    linarith [(abs_le.mp ((A.bracket L i).bound_upper x)).2,(abs_le.mp ((A.bracket L i).bound_lower x)).1]
  have hWπ (i : D L) : (∫ x, W i x ∂M.prior) ≤ a := by
    refine (A₀.terminal_prior_mean _ i).trans ?_
    unfold a
    rw [← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  have hF := A.occupiedLower_properties hG hσ b
  have hV := E.source n (A.occupiedLower b) (fun i => (hF i).1)
    (fun i x => ((hF i).2.1 x).trans (by norm_num)) (fun i => (hF i).2.2)
  have hU (j : ℕ) := E.source n (A.link j)
    (fun i => (A.link_properties j i).1) (fun i => (A.link_properties j i).2.1)
    (floorStride_link A₀ hs j)
  obtain ⟨R₀,hR₀,hbnd,_,hdom⟩ := E.history n W hWm hWn hWb hWπ
  let R := sqrt (population n) • R₀
  have hR : MemLp R p μ := hR₀.const_smul _
  let Y := (V + ∑ j ∈ Finset.Ico b L, U j) + R
  have hSum : MemLp (∑ j ∈ Finset.Ico b L, U j) p μ := by
    exact memLp_finsetSum' (Finset.Ico b L) (f := U) fun j _ => (hU j).1
  have hY : MemLp Y p μ := (hV.1.add hSum).add hR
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
    have hgr := hdom ω j (G i - lower L j)
      ((hG i).sub (A.bracket L j).measurable_lower)
      (fun x => sub_nonneg.mpr ((hc x).1))
      (fun x => sub_le_sub_right (hc x).2 _)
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
      apply add_le_add
      · apply add_le_add
        · have he : (1 + 1/(2:ℝ)^b)^θ ≤ 1 + 1/(2:ℝ)^b :=
            rpow_le_self_of_one_le (by simp [b]) E.theta.2
          exact hV.2.trans (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right he (sqrt_nonneg _)) le_rfl) E.pos.le)
        · apply Finset.sum_le_sum
          intro j _
          have h := (hU j).2
          simp only [Fintype.card_prod,Nat.cast_mul,← mul_assoc] at h
          refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) E.pos.le)
          · apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
            refine (floor_stride_pow hθ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans ?_
            rw [pow_succ]
            field_simp
            norm_num
          · apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
            have hl : 1 ≤ (3:ℝ) * Fintype.card (C ((j+1+1)*s)) * Fintype.card (C ((j+1)*s)) :=
              one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
                (by exact_mod_cast (Fintype.card_pos (α := C ((j+1+1)*s)))))
                (by exact_mod_cast (Fintype.card_pos (α := C ((j+1)*s))))
            exact le_mul_of_one_le_left (add_nonneg (log_nonneg hl) (Nat.cast_nonneg _)) (by norm_num)
      · unfold R
        rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (sqrt_nonneg _)]
        exact (mul_le_mul_of_nonneg_left hbnd (sqrt_nonneg _)).trans
          (floor_terminal_cost S E n L hθ hp E.pos.le _ Fintype.card_pos)

end ParticleReview.AdaptiveRule
