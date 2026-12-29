module

public import ParticleHorizonRecordDrift
public import ParticleHorizonSource
import RefreshAdaptiveRadius

/-! # Exponential horizon bounds for centered records

The factorial depth expansion at rate five costs an exponential times
a quadratic in the horizon. One further unit in the exponent absorbs
this quadratic. The rate works for every positive integer moment. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d m : ℕ} {M : Model d}

/-- A sufficient exponent for the source, shell and depth terms together. -/
def recordExponent (M : Model d) : ℝ := sourceExponent M + 6

theorem recordExponent_pos (M : Model d) : 0 < recordExponent M :=
  add_pos (sourceExponent_pos M) (by norm_num)

private theorem horizon_quadratic {H x : ℝ} (hH : 0 ≤ H) (hx : 1 ≤ x) :
    x^2 + 2*x*(5*H) + (5*H)^2 + 5*H + 1 ≤ 100 * exp H * x^2 := by
  have hxx : x ≤ x^2 := by nlinarith
  have hx2 : 1 ≤ x^2 := hx.trans hxx
  have he : (H/2+1)^2 ≤ exp H := by
    have h := pow_le_pow_left₀ (by positivity) (add_one_le_exp (H/2)) 2
    rwa [sq (exp _), ← exp_add, add_halves] at h
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 100)) (sq_nonneg x))
  have h1 := mul_le_mul_of_nonneg_right hxx hH
  have h2 := mul_le_mul_of_nonneg_right hx2 hH
  have h3 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg H)
  linarith only [hx2,h1,h2,h3,hH]

variable (S : RefreshSchedule M)

/-- Uniform over horizons, depths, rows and finite deterministic families
of bounded Borel leaves. The supremum includes arbitrary real cut parameters
and the final interpolated birth. -/
theorem horizon_word [NeZero m] (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {H : ℝ}, 0 ≤ H →
      ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
        (∀ i x, |F i x| ≤ 1) → ∀ k n : ℕ,
          let X := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord F k n ω t
          MemLp X p (runLaw M.toSamplerData n) ∧
            lpNorm X p (runLaw M.toSamplerData n) ≤
              A * exp (recordExponent M * H) * ((k:ℝ)+1)^2 := by
  obtain ⟨A,hA,hsrc⟩ := horizon_source S (m := m+1) (S.invariant_moves hrev) p hp
  refine ⟨100*A,by positivity,?_⟩
  intro H hH F hF hb k n
  apply S.wordOrbitRecord_moment_of_adjoin_one hF hb k n hH
  intro G hG bG h₁
  let B := A * exp (sourceExponent M * H)
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨he,h⟩ := hsrc hH
  obtain ⟨hm,hE⟩ := S.wordOrbitDriftError_moments_bins (S.invariant_moves hrev) n p hp hH
  obtain ⟨hx,hx'⟩ := S.wordOrbitRecord_moment_of_recursion_order
    (by exact_mod_cast hp : (1:ENNReal) ≤ p) hG bG n hH (by norm_num : (0:ℝ) ≤ 5)
    hB hB _ hm (hE.trans he) (S.wordOrbitDriftError_nonneg n hH)
    (fun j => h G hG bG j n)
    (fun j ω _ ht => S.intervalIntegrable_wordOrbitRecord hG bG j n ω ht.1)
    (fun j ω _ ht => horizon_recursion S hrev hG bG 0 h₁ j n ω ht) k
  refine ⟨hx,hx'.trans ?_⟩
  have hq := horizon_quadratic hH (show 1 ≤ (k:ℝ)+1 by simp)
  rw [← mul_add_one]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hB) (exp_pos _).le).trans_eq
  unfold B recordExponent
  rw [show (sourceExponent M + 6)*H = 5*H + sourceExponent M*H + H by ring,
    exp_add,exp_add]
  ring

/-- A common constant controls the time supremum of each centered
record on the original scheduled law, uniformly over bounded Borel marks. -/
theorem horizon_record (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {H : ℝ}, 0 ≤ H →
      ∀ (n : ℕ) {f : Point d → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
        let X := supError H (fun ω t => S.centeredRecord n ω t f)
        MemLp X p (runLaw M.toSamplerData n) ∧
          lpNorm X p (runLaw M.toSamplerData n) ≤ A * exp (recordExponent M * H) * C := by
  obtain ⟨A,hA,hw⟩ := horizon_word S (m := 1) hrev p hp
  refine ⟨A,hA,?_⟩
  intro H hH n f hf C hb X
  have hC := (abs_nonneg _).trans (hb 0)
  let g := fun x => f x / C
  have hg : Measurable g := hf.div_const C
  have bg (x) : |g x| ≤ 1 := by
    rcases hC.eq_or_lt with rfl | hc
    · simp [g]
    · simp [g,abs_div,abs_of_pos hc,(div_le_one hc).2 (hb x)]
  have he (x) : C*g x = f x := by
    rcases hC.eq_or_lt with rfl | hc
    · simpa using (abs_nonpos_iff.mp (hb x)).symm
    · exact mul_div_cancel₀ _ hc.ne'
  let G := fun _ : Fin 1 => g
  let U := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord G 0 n ω t
  obtain ⟨hm,hu⟩ := hw hH G (fun _ => hg) (fun _ => bg) 0 n
  have hX : X = C • U := by
    funext ω
    change (⨆ t : ClockInterval H, |S.centeredRecord n ω t f|) = C * U ω
    unfold U
    rw [Real.mul_iSup_of_nonneg hC]
    apply iSup_congr
    intro t
    have h := S.centeredRecord_mul n ω t g C
    simp_rw [he] at h
    rw [h,abs_mul,abs_of_nonneg hC]
    congr 1
    apply le_antisymm
    · exact S.le_wordOrbitRecord (F := G) (fun _ => hg) (fun _ => bg) ω t.2.1
        (⟨0,[],le_rfl⟩ : WordOrbitIndex 1 0)
    · apply ciSup_le
      rintro ⟨i,w,hw'⟩
      have hw0 : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw')
      simp [RefreshSchedule.wordOrbitTest,hw0,refreshWordTest,G]
  rw [hX]
  refine ⟨hm.const_smul _,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hC,mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (by simpa [U] using hu) hC

end ParticleReview.Shrinking
