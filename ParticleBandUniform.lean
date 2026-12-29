module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Uniformity over a nonnegative entrance budget

A divergent budget and every finite limiting budget have admissible
representatives. They supply the missing rows of an arbitrary subsequence
without changing its limiting budget. This turns sequential estimates
into one uniform estimate over the full admissible class. -/

@[expose] public section
open Filter Topology Set
namespace ParticleReview.Shrinking
variable {α : Type*}

private theorem extend_eventually {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (P : ℕ → α → Prop) {x y : ℕ → α}
    (hx : ∀ᶠ i in atTop, P (φ i) (x i)) (hy : ∀ᶠ n in atTop, P n (y n)) :
    ∀ᶠ n in atTop, P n (Function.extend φ x y n) := by
  classical
  obtain ⟨i,hi⟩ := eventually_atTop.mp hx
  filter_upwards [hy,eventually_ge_atTop (φ i)] with n hn hge
  by_cases he : ∃ j, φ j = n
  · obtain ⟨j,rfl⟩ := he
    rw [hφ.injective.extend_apply]
    exact hi j (hφ.le_iff_le.mp hge)
  rw [Function.extend_apply' _ _ _ he]
  exact hn

private theorem subseq_budget {ok : ℕ → α → Prop} {R F : ℕ → α → ℝ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : ℕ → α} (hx : ∀ i, ok (φ i) (x i))
    {l : Filter ℝ} (hr : Tendsto (fun i => R (φ i) (x i)) atTop l)
    (hfill : ∃ y : ℕ → α, (∀ᶠ n in atTop, ok n (y n)) ∧
      Tendsto (fun n => R n (y n)) atTop l)
    (h : ∀ y : ℕ → α, (∀ᶠ n in atTop, ok n (y n)) →
      Tendsto (fun n => R n (y n)) atTop l → Tendsto (fun n => F n (y n)) atTop (𝓝 0)) :
    Tendsto (fun i => F (φ i) (x i)) atTop (𝓝 0) := by
  obtain ⟨y,hy,ht⟩ := hfill
  have hlim : Tendsto (fun n => R n (Function.extend φ x y n)) atTop l := by
    intro s hs
    exact extend_eventually hφ (fun n z => R n z ∈ s) (hr.eventually hs) (ht.eventually hs)
  have hf := h _ (extend_eventually hφ ok (Eventually.of_forall hx) hy) hlim
  refine (hf.comp hφ.tendsto_atTop).congr fun i => ?_
  rw [Function.comp_apply,hφ.injective.extend_apply]

/-- One row threshold works for every admissible parameter, including
parameters whose budgets oscillate between different regimes. -/
theorem band_uniform (ok : ℕ → α → Prop) (R F : ℕ → α → ℝ)
    (hn : ∀ᶠ n in atTop, ∀ x, ok n x → 0 ≤ R n x)
    (hfill : ∀ τ : ℝ, 0 ≤ τ → ∃ y : ℕ → α, (∀ᶠ n in atTop, ok n (y n)) ∧
      Tendsto (fun n => R n (y n)) atTop (𝓝 τ))
    (htop : ∃ y : ℕ → α, (∀ᶠ n in atTop, ok n (y n)) ∧
      Tendsto (fun n => R n (y n)) atTop atTop)
    (hfin : ∀ y : ℕ → α, (∀ᶠ n in atTop, ok n (y n)) → ∀ τ : ℝ,
      Tendsto (fun n => R n (y n)) atTop (𝓝 τ) → Tendsto (fun n => F n (y n)) atTop (𝓝 0))
    (hinf : ∀ y : ℕ → α, (∀ᶠ n in atTop, ok n (y n)) →
      Tendsto (fun n => R n (y n)) atTop atTop → Tendsto (fun n => F n (y n)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, ok n x → |F n x| < ε := by
  classical
  by_contra hbad
  obtain ⟨φ,hφ,hx⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  push Not at hx
  choose x hgood hlarge using hx
  let r (i : ℕ) := R (φ i) (x i)
  have hexclude {ψ : ℕ → ℕ} (hh : Tendsto (fun i => F (φ (ψ i)) (x (ψ i))) atTop (𝓝 0)) :
      False := by
    obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hh ε he).exists
    rw [Real.dist_eq,sub_zero] at hi
    exact hi.not_ge (hlarge (ψ i))
  by_cases ht : Tendsto r atTop atTop
  · exact hexclude (ψ := id) (subseq_budget hφ hgood ht htop hinf)
  obtain ⟨b,hb⟩ := not_forall.mp (mt tendsto_atTop.mpr ht)
  have hfreq : ∃ᶠ i in atTop, r i ∈ Icc 0 b := by
    refine (not_eventually.mp hb).and_eventually (hφ.tendsto_atTop.eventually hn) |>.mono ?_
    exact fun i hi => ⟨hi.2 _ (hgood i),(lt_of_not_ge hi.1).le⟩
  obtain ⟨τ,hτ,ψ,hψ,hr⟩ := isCompact_Icc.tendsto_subseq' hfreq
  exact hexclude (ψ := ψ) (subseq_budget (hφ.comp hψ) (x := x ∘ ψ)
    (fun i => hgood (ψ i)) hr (hfill τ hτ.1) (fun y hy => hfin y hy τ))

end ParticleReview.Shrinking
