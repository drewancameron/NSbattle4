module

public import BackwardTime
public import BorelBirthBracket

/-! # The completed birth bracket in the covariance of the backward field -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

/-- At a fixed terminal time, the backward test is a bounded Borel curve
with a uniform time modulus on each initial subinterval. -/
theorem backward_testCurve (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ C : ℝ, ∀ x, |g x| ≤ C) → tau M a g = M.massAngularTrace m a g)
    {H w : ℝ} (hH : 0 ≤ H) (hw : H ≤ w) (p : Point d → ℝ) (hp : Measurable p)
    (bp : ∃ C : ℝ, ∀ x, |p x| ≤ C) :
    (∀ s ∈ Icc 0 H, Measurable (backward M s w p)) ∧
    (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |backward M s w p x| ≤ B) ∧
    UniformTimeTest H (fun s => backward M s w p) := by
  have reg := backwardRegular_of_tau_eq_massAngularTrace M hm hτ
  have hunit (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) : tau M a (fun _ => 1) = 1 :=
    (hτ ⟨a,ha⟩ _ measurable_const ⟨1,fun _ => (abs_one : |(1:ℝ)| = 1).le⟩).trans
      (M.massAngularTrace_one hm _)
  obtain ⟨B,hB⟩ := ((reg w) p hp bp 0 w le_rfl (hH.trans hw) le_rfl).2.1
  refine ⟨fun s hs => ((reg w) p hp bp s w hs.1 (hs.2.trans hw) le_rfl).1,
    ⟨B,fun s hs => hB s ⟨hs.1,hs.2.trans hw⟩⟩, ?_⟩
  obtain ⟨C,hC⟩ := bp
  have hC0 := (abs_nonneg _).trans (hC 0)
  apply uniformTimeTest_of_lipschitz (K := 2*C*Real.exp (2*w)) (by positivity)
  exact fun s hs u hu x => abs_backward_sub_le M (reg w) hunit hp hC
    ⟨hs.1, hs.2.trans hw⟩ ⟨hu.1,hu.2.trans hw⟩ x

/-- For bounded Borel terminal tests at two fixed times, the predictable
cross bracket of the backward-tested births converges to the birth term of
`xiCov`. Birth k+1 uses its event time (k+1)/N as in G2T.49. -/
theorem xiCov_completedBirthBracketLLN (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ C : ℝ, ∀ x, |g x| ≤ C) → tau M a g = M.massAngularTrace m a g)
    {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) (f g : Point d → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (bg : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    let init := testCov (fun h => ∫ x, h x ∂M.prior) (backward M 0 t f) (backward M 0 v g)
    Tendsto (fun n => runLaw D n {ω | ε ≤ |xiCov M t f v g - init -
      (∑ k ∈ Finset.range (completed n (min t v)), (runLaw D n)[
        birthInnovation D n k (backward M ((k+1 : ℕ) / population n) t f) *
        birthInnovation D n k (backward M ((k+1 : ℕ) / population n) v g) | completedFiltration D n k] ω) /
        population n|}) atTop (𝓝 0) := by
  let H := min t v
  have hH : 0 ≤ H := le_min ht hv
  obtain ⟨mf,⟨B,bF⟩,uf⟩ := backward_testCurve M hm hτ hH (min_le_left t v) f hf bf
  obtain ⟨mg,⟨C,bG⟩,ug⟩ := backward_testCurve M hm hτ hH (min_le_right t v) g hg bg
  have h := completedBorelTimeBirthBracketLLN_right M hH (fun s => backward M s t f)
    (fun s => backward M s v g) mf mg
    (fun s hs x => (bF s hs x).trans (le_max_left B C))
    (fun s hs x => (bG s hs x).trans (le_max_right B C)) uf ug hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  refine ⟨⟨H,hH,le_rfl⟩, ?_⟩
  simpa only [Set.mem_ofPred_eq, xiCov, add_sub_cancel_left, intervalIntegral.integral_of_le hH,
    integral_Ioc_eq_integral_Ioo] using hω

end NestedSampling
