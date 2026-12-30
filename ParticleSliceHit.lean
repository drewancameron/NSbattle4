module

public import ParticleLocationRead
public import ParticleMixDeadline

/-! # Missing a fixed deadline on a labelled history

A strict post-replacement hit at the deadline counts. For any deadline
past the crossing and any predictable selector, the miss probability
decays faster than every inverse population power. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling Set
namespace ParticleReview.Slice
open Location Menu
variable {E : Type*} {z L : E → ℝ}

def missed (z L : E → ℝ) (δ H : ℝ) (n : ℕ) : Set (History E n) :=
  {ξ | ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ completed n H ∧ History.gap z L δ n k ξ < 0}

variable [MeasurableSpace E]

theorem measurableSet_missed (hz : Measurable z) (hL : Measurable L) (δ H : ℝ) (n : ℕ) :
    MeasurableSet (missed z L δ H n) := by
  apply MeasurableSet.compl
  change MeasurableSet {ξ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ completed n H ∧ History.gap z L δ n k ξ < 0}
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (measurableSet_lt (History.measurable_gap hz hL δ n k)
      measurable_const))

variable {d : ℕ} {M : Model d} {π : Measure E} {ι : Type} [MeasurableSpace ι]
    {K : ι → Fin M.T → Kernel E E}
    (D : Lift M π z K) (C : Selector E ι)

theorem missed_native (L : E → ℝ) (δ H : ℝ) (n : ℕ) :
    nativeHistory D C n ⁻¹' missed z L δ H n = {ζ | D.deadlineMiss C L δ H n ζ} := by
  ext ζ
  change (¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ completed n H ∧ D.targetGap C L δ n ζ k < 0) ↔ _
  exact ⟨fun h k hk hk' => le_of_not_gt fun hg => h ⟨k,hk,hk',hg⟩,
    fun h ⟨k,hk,hk',hg⟩ => (h k hk hk').not_gt hg⟩

variable [IsProbabilityMeasure π] [D.Joint] [D.Stable] [D.Controlled] [MeasurableEq E]
    {i : ℝ → ι} {Q : Selector E ι → Prop} {δ t H B : ℝ}

theorem miss_rate_of_history {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Ω n → History E n} {μ : ∀ n, Measure (Ω n)}
    (hs : D.Stopped L i δ t Q) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∀ x, |L x| ≤ B) (hδ : 0 < δ) (hH : t < H)
    (he : ∀ n, IdentDistrib (nativeHistory D C n) (P n) (targetLaw M π n) (μ n)) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (μ n).real (P n ⁻¹' missed z L δ H n)) atTop (𝓝 0) := by
  have hz : Measurable z := D.rank_eq (i 0) ▸ (D.presentation (i 0)).measurable_rank
  have hr := hs.miss_rate hL h0 hb hδ C (H := fun _ => H)
    ⟨H,hH,Eventually.of_forall fun _ => le_rfl⟩ p
  refine hr.congr fun n => congrArg (population n ^ p * ·) (congrArg ENNReal.toReal ?_)
  rw [← missed_native D C]
  exact (he n).measure_mem_eq (measurableSet_missed hz hL δ H n)

end ParticleReview.Slice
