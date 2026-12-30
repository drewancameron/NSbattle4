module

public import ParticleSharedReadout

/-! # One pool threshold before the score and all fixed tolerances

On row n use finite-prefix convergence with horizon n and error smaller
than 1/N^(n+1). This implies agreement up to every fixed horizon with
failure smaller than every fixed inverse power. The threshold need not
have a computable growth rate. No reversal of the joint measure or
atomlessness of the conditional ranks is required. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared.Draws
open Pool Growing

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {z L : X → ℝ} {π : Measure X} [IsProbabilityMeasure π]
    [MeasurableEq X] (S : Draws D Q z ρ ν)

attribute [local irreducible] Pool.pickIndex Pool.pick

theorem horizon_diagonal (π : Measure X) [IsProbabilityMeasure π] :
    ∃ M : ℕ → ℕ, ∀ m : ℕ → ℕ, (∀ᶠ n in atTop, M n ≤ m n) →
      ∀ (H : ℝ) (d : ℕ), Tendsto (fun n => population n ^ d *
        S.failure π n (m n) (completed n H)) atTop (𝓝 0) := by
  have hN (n) : 0 < population n := by unfold population; positivity
  have h := fun n => eventually_atTop.1
    ((S.prefix_limit π n (completed n (n:ℝ))).eventually
      (gt_mem_nhds (one_div_pos.mpr (pow_pos (hN n) (n+1)))))
  choose M hM using h
  refine ⟨M,?_⟩
  intro m hm H d
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ population n by unfold population; simp)
      tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.const_div_atTop 1) (Eventually.of_forall fun n =>
      mul_nonneg (pow_nonneg (hN n).le _) measureReal_nonneg) ?_
  filter_upwards [hm,eventually_ge_atTop d,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop H)] with n hn hd hh
  have hl : completed n H ≤ completed n (n:ℝ) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hh (hN n).le)
  have hsub : S.failure π n (m n) (completed n H) ≤
      S.failure π n (m n) (completed n (n:ℝ)) :=
    measureReal_mono (fun _ hbad hg => hbad (Slice.Through.mono hg hl))
  calc
    _ ≤ population n ^ n * (1 / population n ^ (n+1)) :=
      mul_le_mul (pow_le_pow_right₀ (show 1 ≤ population n by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]) hd)
        (hsub.trans (hM n _ hn).le) measureReal_nonneg (pow_nonneg (hN n).le _)
    _ = _ := by
      have := hN n
      rw [pow_succ]
      field_simp

/-- One threshold works for every score with proved reference inference.
The same choice also bounds all stopped events for each fixed tolerance. -/
theorem diagonal (π : Measure X) [IsProbabilityMeasure π] :
    ∃ M : ℕ → ℕ, ∀ m : ℕ → ℕ, (∀ᶠ n in atTop, M n ≤ m n) →
      ∀ {L : X → ℝ}, Measurable L → (∀ x, 0 ≤ L x) →
      Slice.Inference π (ρ.prod unitDraw) z (exactDraw S.d S.G) L →
      Comparison true π (ρ.prod unitDraw) (fun n => ρ.prod (blockLaw ν (m n)))
        z L (exactDraw S.d S.G) (fun n => auxiliary (m n) z S.d S.g) ∧
      ∀ {δ : ℝ}, 0 < δ → S.Tracks true π m L δ := by
  obtain ⟨M,hM⟩ := S.horizon_diagonal π
  refine ⟨M,?_⟩
  intro m hm L hL h0 hj
  have ha {δ : ℝ} (hδ : 0 < δ) :
      Agree true π (fun n => jointLaw ρ ν (m n)) z
        (fun n => S.reference (m n)) (fun n => S.finite (m n)) L δ := by
    obtain ⟨t,_,rest⟩ := hj.comparison hδ
    exact agree_of_horizon (μ := fun n => jointLaw ρ ν (m n))
      (F := fun n => S.reference (m n)) (G := fun n => S.finite (m n))
      S.rank hL (fun n => S.exact_history π n (m n)) (rest (lt_add_one t)).1
      (hM m hm (t+1) true.toNat)
  refine ⟨?_, fun {_} hδ => S.tracks (ha hδ)⟩
  exact compare_of_agree (μ := fun n => jointLaw ρ ν (m n))
    (ν := fun n => ρ.prod (blockLaw ν (m n))) (F := fun n => S.reference (m n))
    (G := fun n => S.finite (m n)) (P := fun n => auxiliary (m n) z S.d S.g)
    S.rank hL h0 hj (fun n => S.measurable_reference (m n)) (fun n => S.measurable_finite (m n))
    (fun n => measurable_auxiliary (m n) S.rank S.md S.mg)
    (fun n => S.exact_history π n (m n)) (fun n => S.pool_history π n (m n)) ha

theorem comparison_diagonal (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hj : Slice.Inference π (ρ.prod unitDraw) z (exactDraw S.d S.G) L) :
    ∃ M : ℕ → ℕ, ∀ m : ℕ → ℕ, (∀ᶠ n in atTop, M n ≤ m n) →
      Comparison true π (ρ.prod unitDraw) (fun n => ρ.prod (blockLaw ν (m n)))
        z L (exactDraw S.d S.G) (fun n => auxiliary (m n) z S.d S.g) := by
  obtain ⟨M,hM⟩ := S.diagonal π
  exact ⟨M,fun m hm => (hM m hm hL h0 hj).1⟩

end ParticleReview.Shared.Draws
