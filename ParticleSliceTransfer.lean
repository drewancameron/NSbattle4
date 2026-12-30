module

public import ParticleSliceRare
public import ParticleMixRare

/-! # Transfer of stopped inference through a common strict hit

Only the probability of the exceptional histories enters the bounds.
The exceptional sets need not be measurable. A single bound of order
o(1/N) suffices for the actual variances as well as both weak laws. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Slice
open Pool Location

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {π : Measure E} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z L u : E → ℝ} {F G : ℝ → E → Ω → E} {δ t α β V W : ℝ}

def Agreement (π : Measure E) [IsProbabilityMeasure π] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : E → ℝ) (F G : ℝ → E → Ω → E) (L : E → ℝ) (δ : ℝ) : Prop :=
  ∃ M : ∀ n, Set (DirectNoise E Ω n),
    Tendsto (fun n => population n * (directLaw π μ n).real (M n)) atTop (𝓝 0) ∧
    ∀ n ζ, ζ ∉ M n → ∃ k, 1 ≤ k ∧ History.gap z L δ n k (directHistory z F n ζ) < 0 ∧
      Through (directHistory z F n ζ) (directHistory z G n ζ) k

namespace Agreement

theorem stop (h : Agreement π μ z F G L δ) (hz : Measurable z) (hL : Measurable L)
    (hG : Measurable (fun t : ℝ × E × Ω => G t.1 t.2.1 t.2.2))
    (hs : DirectStop π μ z F L δ t) : DirectStop π μ z G L δ t := by
  obtain ⟨M,hr,he⟩ := h
  have hm : Tendsto (fun n => (directLaw π μ n).real (M n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n =>
      le_mul_of_one_le_left measureReal_nonneg ?_) hr
    unfold population
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm' : Tendsto (fun n => directLaw π μ n (M n)) atTop (𝓝 0) := by
    simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal hm
  have tr (A : ℕ → ℕ → Prop)
      (ha : Tendsto (fun n => directLaw π μ n
        {ζ | A n (directIndex z F L δ n ζ)}) atTop (𝓝 0)) :
      Tendsto (fun n => directLaw π μ n {ζ | A n (directIndex z G L δ n ζ)}) atTop (𝓝 0) := by
    have hb := ha.add hm'
    rw [zero_add] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => bot_le) fun n => (measure_mono ?_).trans (measure_union_le _ _)
    intro ζ hζ
    by_cases hmζ : ζ ∈ M n
    · exact Or.inr hmζ
    obtain ⟨k,hk,hg,hp⟩ := he n ζ hmζ
    have hi : directIndex z F L δ n ζ = directIndex z G L δ n ζ := (hp.index hk hg).1
    exact Or.inl (show A n (directIndex z F L δ n ζ) by rw [hi]; exact hζ)
  exact ⟨hs.positive, hs.crossing, hs.before, hs.after,
    fun n => (History.measurable_index hz hL δ n).comp (measurable_directHistory hz hG n),
    tr (fun _ k => k = 0) hs.miss, fun ε hε =>
      tr (fun n k => ε ≤ |(k : ℝ) / population n - t|) (hs.consistent ε hε)⟩

theorem reports (h : Agreement π μ z F G L δ) (hz : Measurable z) (hL : Measurable L)
    (hG : Measurable (fun t : ℝ × E × Ω => G t.1 t.2.1 t.2.2))
    (h0 : ∀ x, 0 ≤ L x) (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U)
    (hr : DirectReports π μ z F L u δ t α β V W) : DirectReports π μ z G L u δ t α β V W := by
  obtain ⟨M,hrate,he⟩ := h
  obtain ⟨U,hb⟩ := bu
  have tr {c v : ℝ} (R : ∀ n, History E n → ℝ) (hm : ∀ n, Measurable (R n))
      (hbound : ∀ n P, |R n P| ≤ U)
      (heq : ∀ n (P Q : History E n) k, 1 ≤ k → History.gap z L δ n k P < 0 →
        Through P Q k → R n P = R n Q)
      (href : Mix.Report (directLaw π μ) (fun n ζ => R n (directHistory z F n ζ)) c v) :
      Mix.Report (directLaw π μ) (fun n ζ => R n (directHistory z G n ζ)) c v := by
    refine href.transfer (fun n => (hm n).comp (measurable_directHistory hz hG n))
      (fun n => ae_of_all _ fun _ => hbound n _) (fun n => ae_of_all _ fun _ => hbound n _) ?_
    refine squeeze_zero (fun n => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
      (fun n => mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by unfold population; positivity))
      hrate
    intro ζ hζ
    by_contra hn
    obtain ⟨k,hk,hg,hp⟩ := he n ζ hn
    exact hζ (heq n _ _ k hk hg hp)
  let T := fun (D : ℝ → E → Ω → E) (J : ∀ n, History E n → ℕ) =>
    Mix.Report (directLaw π μ) (fun n ζ => History.total z u n
      (J n (directHistory z D n ζ)) (directHistory z D n ζ)) α V ∧
    Mix.Report (directLaw π μ) (fun n ζ => History.posterior z L u n
      (J n (directHistory z D n ζ)) (directHistory z D n ζ)) β W
  have both (J : ∀ n, History E n → ℕ) (hm : ∀ n, Measurable (J n))
      (hj : ∀ n (P Q : History E n) k, 1 ≤ k → History.gap z L δ n k P < 0 →
        Through P Q k → J n P = J n Q ∧ J n P ≤ k) (ref : T F J) : T G J := by
    constructor
    · refine tr (fun n P => History.total z u n (J n P) P)
        (fun n => History.measurable_total_index hz hu (hm n))
        (fun _ P => total_bound hb z P _) ?_ ref.1
      intro n P Q k hk hg hp
      obtain ⟨h1,h2⟩ := hj n P Q k hk hg hp
      rw [← h1]
      exact (hp.mono h2).total z u
    · refine tr (fun n P => History.posterior z L u n (J n P) P)
        (fun n => History.measurable_posterior_index hz hL hu (hm n))
        (fun _ P => posterior_bound h0 hb z P _) ?_ ref.2
      intro n P Q k hk hg hp
      obtain ⟨h1,h2⟩ := hj n P Q k hk hg hp
      rw [← h1]
      exact (hp.mono h2).posterior z L u
  exact ⟨both _ (History.measurable_index hz hL δ) (fun _ _ _ _ hk hg hp => hp.index hk hg) hr.1,
    fun b hb => both _ (fun n => History.measurable_deadline hz hL δ (b n) n)
      (fun n _ _ _ hk hg hp => hp.deadline hk hg (b n)) (hr.2 b hb)⟩

end Agreement
end ParticleReview.Slice
