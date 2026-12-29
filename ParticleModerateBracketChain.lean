module

public import HigherWordSourceMoments
public import WordDifferenceSource

/-! # Source chains with variable moment order

Use resolution appropriate to a population of size N/p, retaining the row
of size N in the probability law. Each term of the p-th moment estimate
then costs at most twice the square root of p times its first-moment
analogue, including the positive remainder at the terminal resolution.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Moderate

variable {d : ℕ}

private theorem log_step {p h : ℝ} (hp : 1 ≤ p) (hh : 0 ≤ h) :
    h+p ≤ p*(h+1) := by nlinarith

private theorem bernstein_step {p N U h a b κ : ℝ}
    (hp : 1 ≤ p) (hu : 0 < U) (hnu : p*U ≤ N)
    (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hκ : 0 ≤ κ) :
    κ*(a*sqrt (h+p) + b*(h+p)/sqrt N) ≤
      2*sqrt p*(κ*(a*sqrt (h+1) + b*(h+1)/sqrt U)) := by
  have hp0 : 0 < p := by linarith
  have hsu : 0 < sqrt p * sqrt U := by positivity
  have hsq : sqrt p * sqrt U ≤ sqrt N := by rw [← Real.sqrt_mul hp0.le]; gcongr
  have hs : sqrt (h+p) ≤ sqrt p * sqrt (h+1) := by
    rw [← Real.sqrt_mul hp0.le]
    exact Real.sqrt_le_sqrt (log_step hp hh)
  calc
    _ ≤ κ*(a*(sqrt p*sqrt (h+1)) + b*(p*(h+1))/(sqrt p*sqrt U)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hs ha)
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (log_step hp hh) hb)
          hsu hsq)) hκ
    _ = sqrt p*(κ*(a*sqrt (h+1) + b*(h+1)/sqrt U)) := by
      field_simp
      rw [Real.sq_sqrt hp0.le]
      ring
    _ ≤ _ := by linarith only [show 0 ≤ sqrt p*(κ*(a*sqrt (h+1) + b*(h+1)/sqrt U)) by positivity]

private theorem terminal_step {p N U h a b : ℝ}
    (hp : 1 ≤ p) (hu : 0 < U) (hnu : p*U ≤ N) (hu' : N ≤ 2*(p*U))
    (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sqrt N*(b*a + b/N*(h+p)+a) ≤ 2*sqrt p*(sqrt U*(b*a + b/U*(h+1)+a)) := by
  have hp0 : 0 < p := by linarith
  have hs : sqrt N ≤ 2*sqrt p*sqrt U := by
    rw [mul_assoc,← Real.sqrt_mul hp0.le]
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith⟩
  have hl : b/N*(h+p) ≤ b/U*(h+1) := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (log_step hp hh) hb)
      (show 0 < p*U by positivity) hnu).trans_eq
    field_simp
  rw [← mul_assoc (2*sqrt p)]
  exact mul_le_mul hs (add_le_add (add_le_add le_rfl hl) le_rfl)
    (by have : 0 < N := (by positivity : 0 < p*U).trans_le hnu; positivity) (by positivity)

theorem chain_comparison (n p u : ℕ) (hp : 0 < p)
    (hnu : (p:ℝ)*population u ≤ population n)
    (hu' : population n ≤ 2*((p:ℝ)*population u))
    (c : ℕ → ℕ) {κ K B σ : ℝ} (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hc : ∀ j, 0 < c j) (j L : ℕ) :
    localizedChainRaw n p c κ K B σ j L ≤
      2*sqrt p*localizedChainRaw u 1 c κ K B σ j L := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hu : 0 < population u := by unfold population; positivity
  have hc' (k) : 1 ≤ (c k:ℝ) := by exact_mod_cast hc k
  have h₀ (k) := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 3) (hc' k)
  unfold localizedChainRaw
  simp only [Nat.cast_one]
  rw [mul_add (2*sqrt _),mul_add (2*sqrt _),Finset.mul_sum]
  refine add_le_add (add_le_add ?_ (Finset.sum_le_sum ?_)) ?_
  · simpa only [one_mul,population] using bernstein_step hp' hu hnu (log_nonneg (h₀ j))
      (show 0 ≤ σ+1/(2:ℝ)^j by positivity) zero_le_one hκ
  · intro k _
    exact bernstein_step hp' hu hnu
      (log_nonneg (one_le_mul_of_one_le_of_one_le (h₀ (k+1)) (hc' k)))
      (by positivity) (by norm_num) hκ
  · exact terminal_step hp' hu hnu hu' (log_nonneg (hc' L)) (by positivity) (by positivity)

theorem chain_moment {ι : Type*} [Nonempty ι] {C : ℕ → Type*}
    [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] {M : Model d} {G : ι → Point d → ℝ}
    (A : SourceBrackets M G C) (n p u : ℕ) (hp : 0 < p)
    (hnu : (p:ℝ)*population u ≤ population n)
    (hu' : population n ≤ 2*((p:ℝ)*population u)) {H : ℝ} (hH : 0 ≤ H)
    (hG : ∀ i, Measurable (G i)) {σ v : ℝ} (hσ : ∀ i, lpNorm (G i) 2 M.prior ≤ σ)
    (hσ₁ : σ ≤ 1) (hv : 1 ≤ v) (hlog : ∀ j, log (Fintype.card (C j):ℝ) ≤ v*((j:ℝ)+1))
    (hSup : Measurable (fun ω => ⨆ i, supError H (interpolatedSource M.toSamplerData n (G i)) ω)) :
    let X := fun ω => ⨆ i, supError H (interpolatedSource M.toSamplerData n (G i)) ω
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      2*sqrt p*(localizedSourceConstant M H 1 * (sqrt v * sourcePsi σ + v * sourceRho u)) := by
  obtain ⟨hm,hb⟩ := A.finite_localized_source_chain n p hp hH _ _ (localizedChainStart_le u σ) hG hσ hSup
  have hs := lpNorm_nonneg.trans (hσ (Classical.arbitrary ι))
  have hκ := sourceConcentrationConstant_nonneg M hH
  have hc (j) : 0 < Fintype.card (C j) := Fintype.card_pos
  refine ⟨hm,hb.trans ((chain_comparison n p u hp hnu hu' _ hκ
    (exp_nonneg _) (by positivity) hs hc _ _).trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (localizedChainRaw_le u 1 _ hv hκ
    (exp_nonneg _) (by positivity) hs hσ₁ hc hlog) (by positivity)

end ParticleReview.Moderate
