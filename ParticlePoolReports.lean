module

public import ParticlePoolHistory
public import ParticleLocationStops

/-! # Stopping and reports for a direct conditional pool

All readouts use the labelled history alone. The first strict hit reports
zero on a miss, and a finite search reports its last completed index. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling Set
namespace ParticleReview.Pool
open Menu Location
variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

def directIndex (z : E → ℝ) (F : ℝ → E → Ω → E) (L : E → ℝ) (δ : ℝ) (n : ℕ) :
    DirectNoise E Ω n → ℕ :=
  History.index z L δ n ∘ directHistory z F n

structure DirectStop (π : Measure E) [IsProbabilityMeasure π] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : E → ℝ) (F : ℝ → E → Ω → E) (L : E → ℝ) (δ t : ℝ) : Prop where
  positive : 0 < t
  crossing : gapCentre π z L δ t = 0
  before : ∀ s, 0 ≤ s → s < t → 0 < gapCentre π z L δ s
  after : ∀ s, t < s → gapCentre π z L δ s < 0
  measurable : ∀ n, Measurable (directIndex z F L δ n)
  miss : Tendsto (fun n => directLaw π μ n {ζ | directIndex z F L δ n ζ = 0}) atTop (𝓝 0)
  consistent : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => directLaw π μ n
    {ζ | ε ≤ |(directIndex z F L δ n ζ : ℝ) / population n - t|}) atTop (𝓝 0)

variable {M : Model d} {π : Measure E} [IsProbabilityMeasure π] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {z L u : E → ℝ} {F : ℝ → E → Ω → E}
    {ι : Type} [MeasurableSpace ι] {K : ι → Fin M.T → Kernel E E}
    (D : Lift M π z K) [D.Joint] (C : Selector E ι) {i : ℝ → ι}
    {δ t : ℝ} {Q : Selector E ι → Prop}

theorem DirectStop.unique (h : DirectStop π μ z F L δ t)
    {s : ℝ} (hs : 0 ≤ s) (he : gapCentre π z L δ s = 0) : s = t := by
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact ((h.before s hs hlt).ne' he).elim
  · exact heq
  · exact ((h.after s hgt).ne he).elim

theorem direct_stop (hF : Measurable (fun t : ℝ × E × Ω => F t.1 t.2.1 t.2.2))
    (hl : WalkLaw D C μ F) (hL : Measurable L) (hs : D.Stopped L i δ t Q) :
    DirectStop π μ z F L δ t := by
  have hz : Measurable z := D.rank_eq (i 0) ▸ (D.presentation (i 0)).measurable_rank
  have he (n : ℕ) :
      IdentDistrib (D.targetIndex C L δ n) (directIndex z F L δ n)
        (targetLaw M π n) (directLaw π μ n) :=
    (history_law D C hF hl n).comp (History.measurable_index hz hL δ n)
  refine ⟨hs.positive,hs.crossing,hs.before,hs.after,
    fun n => (History.measurable_index hz hL δ n).comp
      (measurable_directHistory hz hF n),?_,?_⟩
  · refine (hs.miss C).congr fun n => ?_
    rw [← show (D.targetIndex C L δ n ⁻¹' {0}) =
        {ζ | ¬ D.targetHit C L δ n ζ} from Set.ext fun _ => D.targetIndex_eq_zero_iff C]
    exact (he n).measure_mem_eq (measurableSet_singleton 0)
  · intro ε hε
    refine (hs.consistent C ε hε).congr fun n => ?_
    exact (he n).measure_mem_eq (s := {k : ℕ | ε ≤ |(k : ℝ) / population n - t|})
      (Set.to_countable _).measurableSet

/-- Both variances are shared across the uncapped and finite searches. -/
def DirectReports (π : Measure E) [IsProbabilityMeasure π] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : E → ℝ) (F : ℝ → E → Ω → E) (L u : E → ℝ)
    (δ t α β V W : ℝ) : Prop :=
  let P := directHistory z F
  let R := fun J : ∀ n, History E n → ℕ =>
    Mix.Report (directLaw π μ)
      (fun n ζ => History.total z u n (J n (P n ζ)) (P n ζ)) α V ∧
    Mix.Report (directLaw π μ)
      (fun n ζ => History.posterior z L u n (J n (P n ζ)) (P n ζ)) β W
  R (History.index z L δ) ∧
  ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
    R (fun n => History.deadline z L δ (b n) n)

def NativeReports (L u : E → ℝ) (δ t α β V W : ℝ) : Prop :=
  let R := fun J : ∀ n, TargetNoise M E n → ℕ =>
    Mix.Report (targetLaw M π) (fun n ζ => D.targetTotal C n ζ (J n ζ) u) α V ∧
    Mix.Report (targetLaw M π) (fun n ζ => D.targetPosterior C L u n ζ (J n ζ)) β W
  R (D.targetIndex C L δ) ∧
  ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
    R (fun n => D.deadlineIndex C L δ (b n) n)

theorem transfer_reports {α β V W : ℝ}
    (hF : Measurable (fun t : ℝ × E × Ω => F t.1 t.2.1 t.2.2))
    (hl : WalkLaw D C μ F) (hz : Measurable z) (hL : Measurable L) (hu : Measurable u)
    (hs : NativeReports D C L u δ t α β V W) : DirectReports π μ z F L u δ t α β V W := by
  let P := directHistory z F
  let R := fun J : ∀ n, History E n → ℕ =>
    Mix.Report (directLaw π μ)
      (fun n ζ => History.total z u n (J n (P n ζ)) (P n ζ)) α V ∧
    Mix.Report (directLaw π μ)
      (fun n ζ => History.posterior z L u n (J n (P n ζ)) (P n ζ)) β W
  have he := history_law D C hF hl
  have hm := measurable_directHistory hz hF
  have transfer (J : ∀ n, History E n → ℕ) (hJ : ∀ n, Measurable (J n))
      (h₁ : Mix.Report (targetLaw M π)
        (fun n ζ => History.total z u n (J n (nativeHistory D C n ζ))
          (nativeHistory D C n ζ)) α V)
      (h₂ : Mix.Report (targetLaw M π)
        (fun n ζ => History.posterior z L u n (J n (nativeHistory D C n ζ))
          (nativeHistory D C n ζ)) β W) : R J :=
    ⟨report_of_history he hm
        (R := fun n ζ => History.total z u n (J n ζ) ζ)
        (fun n => History.measurable_total_index hz hu (hJ n)) (fun _ _ => rfl) h₁,
      report_of_history he hm
        (R := fun n ζ => History.posterior z L u n (J n ζ) ζ)
        (fun n => History.measurable_posterior_index hz hL hu (hJ n)) (fun _ _ => rfl) h₂⟩
  exact ⟨transfer _ (History.measurable_index hz hL δ) hs.1.1 hs.1.2,
    fun b hb => transfer _ (fun n => History.measurable_deadline hz hL δ (b n) n)
      (hs.2 b hb).1 (hs.2 b hb).2⟩

/-- The deterministic clock and the direct pool share marginal limits,
including scaled biases and actual variances. -/
theorem direct_reports [MeasurableEq E] [D.Stable] [D.Controlled]
    (hF : Measurable (fun t : ℝ × E × Ω => F t.1 t.2.1 t.2.2))
    (hl : WalkLaw D C μ F) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B) (hδ : 0 < δ) (hs : D.Stopped L i δ t Q)
    (hC : Q C) (href : Q (clock E i)) (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) :
    ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧
      DirectReports π μ z F L u δ t (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W ∧
      NativeReports D (clock E i) L u δ t (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨V,hV,tot⟩ := hs.total_deadline hL h0 hB hδ hu bu
  obtain ⟨W,hW,post⟩ := hs.posterior_deadline hL h0 hB hδ hu bu
  have both (A : Selector E ι) (hA : Q A) :
      NativeReports D A L u δ t (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W :=
    ⟨⟨(tot A hA).1,(post A hA).1⟩,fun b h => ⟨(tot A hA).2 b h,(post A hA).2 b h⟩⟩
  have hz : Measurable z := D.rank_eq (i 0) ▸ (D.presentation (i 0)).measurable_rank
  exact ⟨V,W,hV,hW,transfer_reports D C hF hl hz hL hu (both C hC),both _ href⟩

end ParticleReview.Pool
