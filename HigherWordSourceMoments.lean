module

public import LocalizedSourceChain
public import SourceRateLimits
public import WordSourceChaining

/-! # Localized source moments and their full mixed-word specialization (G4.16–18) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace NestedSampling
variable {d m : ℕ}

/-- The constant in G4.16 depends only on the moment order, the horizon and
the number of Metropolis attempts. -/
def localizedSourceConstant (M : Model d) (H : ℝ) (p : ℕ) : ℝ :=
  localizedChainConstant p (sourceConcentrationConstant M H) (historyConcentrationConstant M H)
    (1+(2*H+1)*2^M.T)

theorem localizedSourceConstant_nonneg (M : Model d) {H : ℝ} (hH : 0 ≤ H) (p : ℕ) :
    0 ≤ localizedSourceConstant M H p := by
  unfold localizedSourceConstant localizedChainConstant historyConcentrationConstant
  have := sourceConcentrationConstant_nonneg M hH
  positivity

/-- G4.16 on the original row for any measurable source supremum. The class
radius is taken under the prior, including when the radius is zero. -/
theorem SourceBrackets.localized_source_rate {ι : Type*} [Nonempty ι] {C : ℕ → Type*}
    [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] {M : Model d} {G : ι → Point d → ℝ}
    (A : SourceBrackets M G C) (n p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H)
    (hG : ∀ i, Measurable (G i)) {σ v : ℝ} (hσ : ∀ i, lpNorm (G i) 2 M.prior ≤ σ)
    (hσ₁ : σ ≤ 1) (hv : 1 ≤ v) (hlog : ∀ j, log (Fintype.card (C j):ℝ) ≤ v*((j:ℝ)+1))
    (hSup : Measurable (fun ω => ⨆ i, supError H (interpolatedSource M.toSamplerData n (G i)) ω)) :
    let X := fun ω => ⨆ i, supError H (interpolatedSource M.toSamplerData n (G i)) ω
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      localizedSourceConstant M H p * (sqrt v * sourcePsi σ + v * sourceRho n) := by
  obtain ⟨hm, hb⟩ := A.finite_localized_source_chain n p hp hH _ _ (localizedChainStart_le n σ) hG hσ hSup
  exact ⟨hm,hb.trans (localizedChainRaw_le n p _ hv (sourceConcentrationConstant_nonneg M hH)
    (exp_nonneg _) (by positivity) (lpNorm_nonneg.trans (hσ (Classical.arbitrary ι))) hσ₁
    (fun _ => Fintype.card_pos) hlog)⟩

/-- G4.16 under the written countable everywhere pointwise determination hypothesis. -/
theorem SourceBrackets.localized_source_moment {ι q : Type*} [Nonempty ι] [Nonempty q] [Countable q]
    {C : ℕ → Type*} [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
    {M : Model d} {G : ι → Point d → ℝ} (A : SourceBrackets M G C)
    (n p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) (hG : ∀ i, Measurable (G i))
    {σ v : ℝ} (hσ : ∀ i, lpNorm (G i) 2 M.prior ≤ σ) (hσ₁ : σ ≤ 1)
    (hv : 1 ≤ v) (hlog : ∀ j, log (Fintype.card (C j):ℝ) ≤ v*((j:ℝ)+1))
    (r : q → ι) (happrox : ∀ i, ∃ u : ℕ → q, ∀ x,
      Tendsto (fun j => G (r (u j)) x) atTop (𝓝 (G i x))) :
    let X := fun ω => ⨆ i, supError H (interpolatedSource M.toSamplerData n (G i)) ω
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      localizedSourceConstant M H p * (sqrt v * sourcePsi σ + v * sourceRho n) :=
  A.localized_source_rate n p hp hH hG hσ hσ₁ hv hlog
    (measurable_sourceSup_of_pointwise _ n hH hG
      (fun i => (A.bracket 0 (A.select 0 i)).bound_of_contains (A.covers 0 i)) r happrox)

/-- G4.18 for every positive integer order and the entire real-parameter mixed-word
class. One constant works for all rows, depths and Borel leaves in the unit envelope. -/
theorem wordOrbitSource_uniform_order [NeZero m] (M : Model d) (p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n : ℕ,
        MemLp (wordOrbitSource M F k n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (wordOrbitSource M F k n H) p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2 := by
  obtain ⟨R,hR⟩ := sourceRho_bddAbove
  have hR' : 0 ≤ R := (sourceRho_nonneg 0).trans (hR (mem_range_self 0))
  let c := localizedSourceConstant M H p
  let w := fullWordEntropyConstant M m
  have hc : 0 ≤ c := localizedSourceConstant_nonneg M hH p
  have hw : 1 ≤ w := one_le_fullWordEntropyConstant M m
  refine ⟨c * (1+R) * w, by positivity, ?_⟩
  intro F hF hb k n
  let v := w*((k:ℝ)+1)^2
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le hw (one_le_pow₀ (by simp))
  have hv' : 0 ≤ v := zero_le_one.trans hv
  have hsv : sqrt v ≤ v := (Real.sqrt_le_iff).mpr ⟨hv', by nlinarith [mul_nonneg hv' (sub_nonneg.mpr hv)]⟩
  have prop := wordOrbitTest_properties M hF hb (k := k)
  obtain ⟨hm,hh⟩ := (fullWordSourceBrackets M F k hF hb).localized_source_rate n p hp hH
    (fun i => (prop i).1) (σ := 1) (fun i =>
      (lpNorm_mono_real (memLp_const (1:ℝ)) (prop i).2).trans_eq (by simp))
    le_rfl hv (fun j => fullWordTemplate_log_card M m k j (Nat.pos_of_ne_zero (NeZero.ne m)))
    (measurable_wordOrbitSource M hF hb k n hH)
  refine ⟨hm, hh.trans ?_⟩
  simp only [sourcePsi, log_one, sub_zero, sqrt_one, mul_one]
  change c*(sqrt v + v*sourceRho n) ≤ _
  calc
    _ ≤ c*(v + v*R) := mul_le_mul_of_nonneg_left
      (add_le_add hsv (mul_le_mul_of_nonneg_left (hR (mem_range_self n)) hv')) hc
    _ = _ := by dsimp [v]; ring

end NestedSampling
