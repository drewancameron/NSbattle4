module

public import ParticleModeratePeakBase

/-! # Square-integrable majorants on the same inner-cut event -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking.Peak
open ParticleReview.Shrinking.Small
variable {d : ℕ} {M : Model d} {n j : ℕ} {a B : ℝ}
    {E : Set (Noise M.toSamplerData n)}

def Through (M : Model d) (n j : ℕ) (a : ℝ) (E : Set (Noise M.toSamplerData n)) (B : ℝ) : Prop :=
  ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
    (∀ x, a ≤ M.mass x → f x = 0) →
    ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
      lpNorm U 2 (runLaw M.toSamplerData n) ≤ B ∧ ∀ ω ∈ E, ∀ i ≤ j,
        sqrt (population n) * |gridTotal (.gaussian M) f n ω i - ∫ x, f x ∂M.prior| ≤ U ω

theorem Through.atIndex (h : Through M n j a E B) :
    AtIndex (.gaussian M) n j a E (B / sqrt (population n)) := by
  intro f hf bf hs
  obtain ⟨U,hU,hb,hu⟩ := h hf bf hs
  have hR : 0 < sqrt (population n) := by unfold population; positivity
  rw [div_eq_inv_mul]
  apply ((L2Cap.of_norm hU hb).mul (inv_nonneg.mpr hR.le)).upper
  intro ω
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω,le_inv_mul_iff₀ hR]
    exact (hu ω hω _ le_rfl).trans (le_abs_self _)
  · rw [indicator_of_notMem hω]
    positivity

theorem Through.weaken {C : ℝ} (h : Through M n j a E B) (hle : B ≤ C) :
    Through M n j a E C := by
  intro f hf bf hs
  obtain ⟨U,hU,hb,hu⟩ := h hf bf hs
  exact ⟨U,hU,hb.trans hle,hu⟩

theorem prefix_step (M : Model d) (l : ℕ) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ {n j k : ℕ} {a η : ℝ} {E : Set (Noise M.toSamplerData n)},
      0 < a → a ≤ η^2 → 0 < η → η ≤ r l / 2 → 1 / population n ≤ η^2 →
      j ≤ completed n l → completed n l ≤ k →
      Region (.gaussian M) n (completed n l) k a η E →
      ∀ b : ℕ → ℝ, (∀ i < j, Through M n i a E (b i)) →
      Through M n j a E (Y*η + ∑ i ∈ Finset.range j, 2*b i / population n) := by
  let S := RefreshSchedule.gaussian M
  have hl : 0 ≤ (l:ℝ) := by positivity
  obtain ⟨G,hG,hg⟩ := S.scaledCurrentCutoff_moments_order (RefreshSchedule.gaussian_reversible M)
    2 (by decide) hl
  obtain ⟨B,hB,hb⟩ := cutoff_cost_bound S hl
  obtain ⟨D,hD,hd⟩ := gaussian_small_noise M
  obtain ⟨A,hA,ht⟩ := gaussian_total_control M
  obtain ⟨C,hC,hc⟩ := frozen_bound M
  let Y := 5+2*D+B*(2*G+1)+(l:ℝ)*(C*A)
  refine ⟨Y,by unfold Y; positivity,?_⟩
  intro n j k a η E ha hae hη hη' hn hj hk hr b hi f hf bf hs
  let μ := runLaw M.toSamplerData n
  let N := population n
  let R := sqrt N
  have hp : 0 < N := by unfold N population; positivity
  have hR : 0 < R := by unfold R; positivity
  have hη1 : η ≤ 1 := hη'.trans ((half_le_self (exp_pos _).le).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)))
  have hae' : a ≤ η := by nlinarith
  have ha1 : a ∈ Icc (0:ℝ) 1 := ⟨ha.le,hae'.trans hη1⟩
  have hv : a ≤ remainingWeight n j := by
    apply le_trans _ (weight_anti n hj)
    rw [remainingWeight_integer]
    exact hae'.trans (hη'.trans (half_le_self (exp_pos _).le))
  have hs0 : sqrt a ≤ η := Real.sqrt_le_iff.mpr ⟨hη.le,hae⟩
  have hs1 : sqrt (a+1/N) ≤ 2*η := Real.sqrt_le_iff.mpr
    ⟨by positivity,by change 1/N ≤ _ at hn; linarith [sq_nonneg η]⟩
  have hs2 : 4/R ≤ 4*η := by
    have ht : 1/R ≤ η := by
      apply (sq_le_sq₀ (by positivity) hη.le).mp
      rw [div_pow,one_pow,show R^2 = N from Real.sq_sqrt hp.le]
      exact hn
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)
  have hinit := (initial n ha1 hf bf hs).weaken hs0
  have hnoise := ((hd n 0 ha1).2 hf bf hs).weaken (mul_le_mul_of_nonneg_left hs1 hD)
  have hgrid : L2Cap μ (S.scaledCurrentCutoffGrid n l) G := by
    have hw := (hg n).2.2
    norm_num only [Nat.cast_ofNat] at hw
    exact ⟨_,hw.1,hw.2,fun _ => le_rfl⟩
  have hcost := ((hgrid.mul zero_le_two).add (L2Cap.const μ zero_le_one)).mul
    (mul_nonneg hB hη.le)
  let W := fun i => E.indicator (frozenCost M f n i)
  have hw (i) (h : i ∈ Finset.range j) :
      L2Cap μ (W i) ((2*b i+C*A*η)/N) := by
    have hij := Finset.mem_range.mp h
    exact hc (ht n) (Through.atIndex (hi i hij)) ha.le hae' hη (hv.trans (weight_anti n hij.le))
      (fun ω hω => (hr.middle ω hω i (hij.le.trans (hj.trans hk))).1) hf bf hs
  have hsum := L2Cap.sum (Finset.range j) hw
  have hbase := (((hinit.add hnoise).add (L2Cap.const μ (by positivity : 0 ≤ 4/R))).add
    hcost).add hsum
  obtain ⟨U,hU,hU',hle⟩ := hbase
  refine ⟨U,hU,hU'.trans ?_,?_⟩
  · have hJ : (j:ℝ)/N ≤ l := (div_le_iff₀' hp).mpr
      ((Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg hp.le hl)))
    have hJa := mul_le_mul_of_nonneg_right hJ (show 0 ≤ C*A*η by positivity)
    simp only [add_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    unfold Y
    change _ ≤ _ + ∑ i ∈ Finset.range j, 2*b i / N
    simp only [div_eq_mul_inv] at hJa hs2 ⊢
    linarith only [hJa,hs2]
  · intro ω hω i hij
    obtain ⟨hq,hm⟩ := hr.middle ω hω j (hj.trans hk)
    have hu := hb hj ha1 hae' hv hq hm hf bf hs
    apply (base_path hf bf ω hij).trans
    apply le_trans _ (hle ω)
    apply add_le_add (add_le_add le_rfl hu)
    exact le_of_eq (Finset.sum_congr rfl fun r _ => (indicator_of_mem hω (frozenCost M f n r)).symm)

end ParticleReview.Shrinking.Peak
