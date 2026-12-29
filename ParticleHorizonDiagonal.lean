module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # A common growing interval for continuously convergent row statistics

The limit is the same at every finite parameter. Compactness first gives
a uniform statement on each bounded interval. A countable neighborhood
basis then gives one deterministic interval per row, before any choice
of parameters within those intervals.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace ParticleReview.Shrinking
variable {Y : Type*} [TopologicalSpace Y] {y : Y} {F : ℕ → ℝ → Y}

private theorem compact_interval_uniform
    (h : ∀ u : ℕ → ℝ, (∀ n, 1 ≤ u n) → ∀ x, 1 ≤ x → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => F n (u n)) atTop (𝓝 y))
    (b : ℝ) {V : Set Y} (hV : V ∈ 𝓝 y) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc 1 b, F n x ∈ V := by
  classical
  by_contra hbad
  obtain ⟨φ,hφ,hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  push Not at hb
  choose v hv hv' using hb
  obtain ⟨x,hx,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq hv
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  let u := Function.extend σ (v ∘ ψ) (fun _ => x)
  have hu (i) : u (σ i) = v (ψ i) := hσ.injective.extend_apply ..
  have ho (n) (hn : ¬∃ i, σ i = n) : u n = x := Function.extend_apply' _ _ _ hn
  have hu1 (n) : 1 ≤ u n := by
    by_cases hn : ∃ i, σ i = n
    · obtain ⟨i,rfl⟩ := hn
      rw [hu]
      exact (hv _).1
    · rw [ho n hn]
      exact hx.1
  have ht : Tendsto u atTop (𝓝 x) := by
    intro W hW
    change ∀ᶠ n in atTop, u n ∈ W
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hlim.eventually hW)
    filter_upwards [eventually_ge_atTop (σ m)] with n hn
    by_cases he : ∃ i, σ i = n
    · obtain ⟨i,rfl⟩ := he
      rw [hu]
      exact hm _ (hσ.le_iff_le.mp hn)
    · rw [ho _ he]
      exact mem_of_mem_nhds hW
  obtain ⟨i,hi⟩ := (hσ.tendsto_atTop.eventually ((h u hu1 x hx.1 ht).eventually hV)).exists
  rw [hu] at hi
  exact hv' _ hi

/-- The interval grows to infinity, possibly arbitrarily slowly. The
conclusion applies to every deterministic sequence eventually inside it. -/
theorem growing_interval [FirstCountableTopology Y]
    (h : ∀ u : ℕ → ℝ, (∀ n, 1 ≤ u n) → ∀ x, 1 ≤ x → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => F n (u n)) atTop (𝓝 y)) :
    ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      ∀ u : ℕ → ℝ, (∀ᶠ n in atTop, u n ∈ Icc 1 (b n : ℝ)) →
        Tendsto (fun n => F n (u n)) atTop (𝓝 y) := by
  obtain ⟨V,hV⟩ := (𝓝 y).exists_antitone_basis
  choose N hN using fun (i : ℕ) => eventually_atTop.1
    (compact_interval_uniform h (i : ℝ) (hV.toHasBasis.mem_of_mem (i := i) trivial))
  let b n := Nat.findGreatest (fun i => N i ≤ n) n
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (N i)] with n hn hn'
    exact Nat.le_findGreatest hn hn'
  refine ⟨b,fun _ _ hmn => Nat.findGreatest_mono (fun _ h => h.trans hmn) hmn,hb,?_⟩
  intro u hu W hW
  change ∀ᶠ n in atTop, F n (u n) ∈ W
  obtain ⟨i,_,hi⟩ := hV.toHasBasis.mem_iff.mp hW
  filter_upwards [hu,hb.eventually (eventually_ge_atTop i),eventually_ge_atTop (N 0)]
    with n hn hni hn0
  have he : N (b n) ≤ n := Nat.findGreatest_spec (P := fun i => N i ≤ n) (Nat.zero_le n) hn0
  exact hi (hV.antitone hni (hN (b n) n he _ hn))

end ParticleReview.Shrinking
