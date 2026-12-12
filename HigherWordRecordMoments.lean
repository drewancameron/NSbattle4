module

public import HigherAtomMoments
public import HigherWordSourceMoments
public import WordOrbitDrift
public import WordRecordMoment

/-! # Higher moments for mixed physical word records (G4.20–21) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d m : ℕ}

def wordOrbitDriftErrorBoundOrder (p : ℕ) (H : ℝ) : ℝ :=
  H * (((Real.log (2*H+3)+p)/Real.sqrt 2 + 2/Real.exp 1) /
    copyExponent (2*H+1) + 3/Real.sqrt 2)

/-- G4.20 uses the same-time drift estimate, with the atom at the ceiling event. -/
theorem wordOrbitDriftError_moments_order (M : Model d) (n p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    MemLp (wordOrbitDriftError M n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (wordOrbitDriftError M n H) p (runLaw M.toSamplerData n) ≤ wordOrbitDriftErrorBoundOrder p H := by
  let N := population n
  let μ := runLaw M.toSamplerData n
  let A := fun ω => Real.sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω
  let c := 3/Real.sqrt N
  have hA : MemLp A p μ := (lpNorm_scaled_historicalAtomMaximum_le_order M n p hp hH).1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hN : (2:ℝ) ≤ N := by dsimp [N,population]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsmall : c ≤ 3/Real.sqrt 2 := div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt hN)
  let C := fun _ : Noise M.toSamplerData n => c
  have hsum := hA.add (memLp_const (μ := μ) (p := p) c)
  change MemLp (H • (A+C)) p μ ∧ lpNorm (H • (A+C)) p μ ≤ _
  refine ⟨hsum.const_smul _, ?_⟩
  rw [lpNorm_const_smul,Real.nnnorm_of_nonneg hH]
  apply mul_le_mul_of_nonneg_left _ hH
  apply (lpNorm_add_le hA (by exact_mod_cast hp)).trans
  have hcn : lpNorm C p μ = c := by simp [hp.ne',C,Real.norm_eq_abs,abs_of_nonneg hc]
  rw [hcn]
  exact add_le_add (lpNorm_scaled_historicalAtomMaximum_uniform_order M n p hp hH) hsmall

/-- G4.21 given a single G4.18 bound for the whole leaf family. The constant
does not depend on row, depth, or the choice of bounded Borel leaves. -/
theorem wordOrbitRecord_uniform_order_of_source [NeZero m] (M : Model d)
    (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) {B : ℝ} (hB : 0 ≤ B)
    (hsrc : ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n,
        MemLp (wordOrbitSource M F k n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (wordOrbitSource M F k n H) p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (i₁ : Fin m), F i₁ = (fun _ => 1) → ∀ k n,
        let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F k n ω t
        MemLp X p (runLaw M.toSamplerData n) ∧
        lpNorm X p (runLaw M.toSamplerData n) ≤ C*((k:ℝ)+1)^2 := by
  let a := wordOrbitDriftCoefficient H * H
  let E := wordOrbitDriftErrorBoundOrder p H
  have bpos : 0 ≤ wordOrbitDriftCoefficient H := by unfold wordOrbitDriftCoefficient; positivity
  have ha : 0 ≤ a := mul_nonneg bpos hH
  have hE : 0 ≤ E := lpNorm_nonneg.trans (wordOrbitDriftError_moments_order M 0 p hp hH).2
  refine ⟨Real.exp a * (B*(1+2*a+a^2+a)+E), by positivity, ?_⟩
  intro F hF hb i₁ h₁ k n X
  obtain ⟨hm,he⟩ := wordOrbitDriftError_moments_order M n p hp hH
  obtain ⟨hmem,hn⟩ := wordOrbitRecord_moment_of_recursion_order
    (by exact_mod_cast hp : 1 ≤ (p:ENNReal)) M hF hb n hH bpos hB hE
    _ hm he (wordOrbitDriftError_nonneg M n hH) (fun j => hsrc F hF hb j n)
    (fun j ω _ ht => intervalIntegrable_wordOrbitRecord M hF hb j n ω ht.1)
    (fun j ω _ ht => wordOrbitRecord_drift_recursion M hF hb i₁ h₁ j n ω ht) k
  refine ⟨hmem,hn.trans ?_⟩
  rw [mul_assoc (Real.exp a), add_mul _ E, mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos a).le
  have h₁' : 1 ≤ ((k:ℝ)+1)^2 := one_le_pow₀ (by simp)
  have h₂ : (k:ℝ)+1 ≤ ((k:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  apply add_le_add (mul_le_mul_of_nonneg_left _ hB) (le_mul_of_one_le_right hE h₁')
  rw [add_mul _ a (((k:ℝ)+1)^2), add_mul _ (a^2), add_mul 1, one_mul]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left h₂ (by positivity)))
    (le_mul_of_one_le_right (sq_nonneg _) h₁')) (le_mul_of_one_le_right ha h₁')

/-- Adjoining the constant leaf leaves all the old mixed words available.
Thus the recursion can be applied without requiring any of the original
leaves to be constant. -/
theorem wordOrbitRecord_moment_of_adjoin_one [NeZero m] (M : Model d)
    {F : Fin m → Point d → ℝ} (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) {p : ENNReal} {C : ℝ}
    (h : ∀ (G : Fin (m+1) → Point d → ℝ), (∀ i, Measurable (G i)) →
      (∀ i x, |G i x| ≤ 1) → G 0 = (fun _ => 1) →
        let Y := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M G k n ω t
        MemLp Y p (runLaw M.toSamplerData n) ∧ lpNorm Y p (runLaw M.toSamplerData n) ≤ C) :
    let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F k n ω t
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C := by
  intro X
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let G : Fin (m+1) → Point d → ℝ := Fin.cons (fun _ => 1) F
  have hg (i) : Measurable (G i) := by
    cases i using Fin.cases with
    | zero => exact measurable_const
    | succ i => simpa [G] using hf i
  have hbg (i x) : |G i x| ≤ 1 := by
    cases i using Fin.cases with
    | zero => exact abs_one.le
    | succ i => simpa [G] using hb i x
  obtain ⟨hm,hn⟩ := h G hg hbg rfl
  have hdom (ω) : ‖X ω‖ ≤ ⨆ t : ClockInterval H, wordOrbitRecord M G k n ω t := by
    have hx : 0 ≤ X ω := Real.iSup_nonneg fun t : ClockInterval H =>
      (wordOrbitRecord_bounds M hf hb k n ω t.2).1
    rw [Real.norm_of_nonneg hx]
    apply ciSup_le
    intro t
    apply le_trans _ (le_ciSup (f := fun s : ClockInterval H => wordOrbitRecord M G k n ω s)
      ⟨_,forall_mem_range.mpr fun s => (wordOrbitRecord_bounds M hg hbg k n ω s.2).2⟩ t)
    apply ciSup_le
    rintro ⟨i,w⟩
    simpa only [wordOrbitTest,G,Fin.cons_succ] using
      le_wordOrbitRecord M hg hbg ω t.2.1 (⟨i.succ,w⟩ : WordOrbitIndex (m+1) k)
  exact ⟨hm.mono' (measurable_wordOrbitRecord_time_sup M hf hb k n hH).aestronglyMeasurable
    (ae_of_all _ hdom), (lpNorm_mono_real hm hdom).trans hn⟩

/-- G4.21 on the actual rows for families containing the constant-one leaf. -/
theorem wordOrbitRecord_uniform_order [NeZero m] (M : Model d)
    (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (i₁ : Fin m), F i₁ = (fun _ => 1) → ∀ k n,
        let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F k n ω t
        MemLp X p (runLaw M.toSamplerData n) ∧
        lpNorm X p (runLaw M.toSamplerData n) ≤ C*((k:ℝ)+1)^2 := by
  obtain ⟨B,hB,hsrc⟩ := wordOrbitSource_uniform_order (m := m) M p hp hH
  exact wordOrbitRecord_uniform_order_of_source M p hp hH hB hsrc

/-- G4.21 for arbitrary nonempty families of bounded Borel leaves in the
unit envelope. The same constant works for every row, depth, and family. -/
theorem wordOrbitRecord_uniform_order_all [NeZero m] (M : Model d)
    (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n,
        let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F k n ω t
        MemLp X p (runLaw M.toSamplerData n) ∧
        lpNorm X p (runLaw M.toSamplerData n) ≤ C*((k:ℝ)+1)^2 := by
  obtain ⟨C,hC,hword⟩ := wordOrbitRecord_uniform_order (m := m+1) M p hp hH
  exact ⟨C,hC,fun _ hf hb k n => wordOrbitRecord_moment_of_adjoin_one M hf hb k n hH
    (fun G hg hbg h₀ => hword G hg hbg 0 h₀ k n)⟩

end NestedSampling
