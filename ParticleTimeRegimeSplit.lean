module

public import ParticleTimeClosureDefs

/-! # Splitting a schedule into diverging and convergent regimes

A row output converges along every admissible schedule once it converges along
the schedules whose control sequence either diverges or has a finite limit.
A failing schedule has a subsequence staying outside a neighbourhood of the
limit. The control sequence has a further subsequence which diverges or
converges. The rows off that subsequence are replaced by a filler schedule with
the same control limit, so the row index `n` is never changed.
-/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace ParticleReview.Shrinking.TimeClosure

/-- Patching a schedule along a strictly increasing subsequence into a filler
schedule preserves a common limit of the row values. -/
theorem patch_limit {α B : Type} (g : ℕ → α → B) {l : Filter B} {a c : ℕ → α} {i : ℕ → ℕ}
    (hi : StrictMono i) (ha : Tendsto (fun k => g (i k) (a (i k))) atTop l)
    (hc : Tendsto (fun n => g n (c n)) atTop l) :
    Tendsto (fun n => g n (Function.extend i (a ∘ i) c n)) atTop l := by
  intro s hs
  have h1 := ha hs
  have h2 := hc hs
  rw [Filter.mem_map, Filter.mem_atTop_sets] at h1 h2 ⊢
  obtain ⟨K, hK⟩ := h1
  obtain ⟨N, hN⟩ := h2
  refine ⟨max N (i K), fun n hn => ?_⟩
  rw [Set.mem_preimage]
  by_cases h : ∃ k, i k = n
  · obtain ⟨k, rfl⟩ := h
    rw [hi.injective.extend_apply]
    have hk : K ≤ k := hi.le_iff_le.mp (le_trans (le_max_right _ _) hn)
    exact hK k hk
  · rw [Function.extend_apply' _ _ _ h]
    exact hN n (le_trans (le_max_left _ _) hn)

/-- A positive real sequence has a subsequence which either diverges to
infinity or converges to a finite limit. -/
theorem exists_regime_subseq (u : ℕ → ℝ) (hu : ∀ k, 0 < u k) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ l : Filter ℝ,
      (l = atTop ∨ ∃ z : ℝ, l = 𝓝 z) ∧ Tendsto (fun k => u (j k)) atTop l := by
  by_cases htop : Tendsto u atTop atTop
  · exact ⟨id, strictMono_id, atTop, Or.inl rfl, htop⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℝ, ¬ ∀ᶠ k in atTop, m ≤ u k :=
      not_forall.mp fun h => htop (Filter.tendsto_atTop.mpr h)
    have hfreq : ∃ᶠ k in atTop, u k < m :=
      (Filter.not_eventually.mp hm).mono fun k hk => not_le.mp hk
    obtain ⟨φ, hφ, hφm⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hmem : ∀ k, u (φ k) ∈ Icc (0:ℝ) m := fun k => ⟨(hu _).le, (hφm k).le⟩
    obtain ⟨z, -, ψ, hψ, hz⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨φ ∘ ψ, hφ.comp hψ, 𝓝 z, Or.inr ⟨z, rfl⟩, hz⟩

/-- Convergence along every admissible schedule follows from convergence along
the admissible schedules whose control sequence diverges or converges. -/
theorem split_schedules {α B : Type} [TopologicalSpace B] (f : ℕ → α → B) (b : B)
    (P : (ℕ → α) → Prop) (g : ℕ → α → ℝ)
    (hpatch : ∀ a c : ℕ → α, ∀ i : ℕ → ℕ, StrictMono i → P a → P c →
      P (Function.extend i (a ∘ i) c))
    (hpos : ∀ a, P a → ∀ n, 0 < g n (a n))
    (hlim : ∀ a, P a →
      (Tendsto (fun n => g n (a n)) atTop atTop ∨
        ∃ z : ℝ, Tendsto (fun n => g n (a n)) atTop (𝓝 z)) →
      Tendsto (fun n => f n (a n)) atTop (𝓝 b))
    (hfill : ∀ a, P a → ∀ i : ℕ → ℕ, StrictMono i → ∀ l : Filter ℝ,
      (l = atTop ∨ ∃ z : ℝ, l = 𝓝 z) →
      Tendsto (fun k => g (i k) (a (i k))) atTop l →
      ∃ c, P c ∧ Tendsto (fun n => g n (c n)) atTop l)
    (a : ℕ → α) (ha : P a) : Tendsto (fun n => f n (a n)) atTop (𝓝 b) := by
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨i, hi, hbad⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨j, hj, l, hl, hten⟩ :=
    exists_regime_subseq (fun k => g (i k) (a (i k))) (fun k => hpos a ha (i k))
  have hij : StrictMono (i ∘ j) := hi.comp hj
  have hten' : Tendsto (fun k => g ((i ∘ j) k) (a ((i ∘ j) k))) atTop l := hten
  obtain ⟨c, hc, hcl⟩ := hfill a ha (i ∘ j) hij l hl hten'
  have hP : P (Function.extend (i ∘ j) (a ∘ (i ∘ j)) c) := hpatch a c (i ∘ j) hij ha hc
  have hg : Tendsto (fun n => g n (Function.extend (i ∘ j) (a ∘ (i ∘ j)) c n)) atTop l :=
    patch_limit g hij hten' hcl
  have hf : Tendsto (fun n => f n (Function.extend (i ∘ j) (a ∘ (i ∘ j)) c n)) atTop (𝓝 b) := by
    rcases hl with rfl | ⟨z, rfl⟩
    · exact hlim _ hP (Or.inl hg)
    · exact hlim _ hP (Or.inr ⟨z, hg⟩)
  have hsub := hf.comp hij.tendsto_atTop
  obtain ⟨k, hk⟩ := (hsub.eventually hU).exists
  have hk' : f ((i ∘ j) k) (Function.extend (i ∘ j) (a ∘ (i ∘ j)) c ((i ∘ j) k)) ∈ U := hk
  rw [hij.injective.extend_apply] at hk'
  exact hbad (j k) hk'

end ParticleReview.Shrinking.TimeClosure
