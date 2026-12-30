module

public import ParticleSectionLLN
public import ParticleSectionEndpoint
import all ParticleSliceRare

/-! # Consistency of direct section indices

A finite deadline eventually beyond the crossing agrees with the full
search except on the miss event of a single fixed horizon. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {δ t H : ℝ}

/-- The rescaled index tends in outer probability to a deterministic time. -/
def SectionConsistent (π : Measure X) (μ : Measure Ω) (t : ℝ)
    (J : ∀ n, DirectNoise X Ω n → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (directLaw π μ n).real
    {ζ | ε ≤ |(J n ζ : ℝ) / population n - t|}) atTop (𝓝 0)

theorem SectionConsistent.beyond {J : ∀ n, DirectNoise X Ω n → ℕ}
    (hJ : SectionConsistent π μ t J) (hH : t < H) :
    Tendsto (fun n => (directLaw π μ n).real
      {ζ | NestedSampling.completed n H < J n ζ}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => measureReal_mono ?_) (hJ (H - t) (sub_pos.mpr hH))
  intro ζ hζ
  have hn : 0 < population n := by unfold population; positivity
  have h : H < (J n ζ : ℝ) / population n :=
    (lt_div_iff₀' hn).mpr (Nat.lt_of_floor_lt hζ)
  exact (sub_le_sub h.le (le_refl t)).trans (le_abs_self _)

theorem SectionStop.uncapped (h : SectionStop π μ z F L δ t) :
    SectionConsistent π μ t (fun n ζ => History.index z L δ n (directHistory z F n ζ)) := by
  intro ε hε
  simpa only [pow_zero,one_mul,Set.preimage_ofPred_eq] using h.index hε 0

theorem SectionStop.capped_small (h : SectionStop π μ z F L δ t) (b : ℕ → ℝ)
    (hb : ∃ c > t, ∀ᶠ n in atTop, c ≤ b n) {ε : ℝ} (hε : 0 < ε) :
    Slice.Small π μ z F (fun n => {P |
      ε ≤ |(History.deadline z L δ (b n) n P : ℝ) / population n - t|}) := by
  obtain ⟨c,hc,hb⟩ := hb
  intro p
  refine squeeze_zero' (.of_forall fun _ => mul_nonneg (by unfold population; positivity)
    measureReal_nonneg) ?_ ((h.miss hc).union (h.index hε) p)
  filter_upwards [hb] with n hn
  refine mul_le_mul_of_nonneg_left (measureReal_mono (Set.preimage_mono ?_))
    (by unfold population; positivity)
  intro P hP
  by_cases he : P ∈ Slice.missed z L δ c n
  · exact .inl he
  obtain ⟨k,hk,hkc,hg⟩ := not_not.mp he
  have hkb : k ≤ NestedSampling.completed n (b n) := hkc.trans
    (Nat.floor_mono (mul_le_mul_of_nonneg_left hn (by unfold population; positivity)))
  have hi := (Slice.first_spec hk hg).2.1.trans hkb
  change ε ≤ |(History.deadline z L δ (b n) n P : ℝ) / population n - t| at hP
  rw [Slice.deadline_min hk hg,min_eq_left hi] at hP
  exact .inr hP

theorem SectionStop.capped (h : SectionStop π μ z F L δ t) (b : ℕ → ℝ)
    (hb : ∃ c > t, ∀ᶠ n in atTop, c ≤ b n) :
    SectionConsistent π μ t
      (fun n ζ => History.deadline z L δ (b n) n (directHistory z F n ζ)) := by
  intro ε hε
  simpa only [pow_zero,one_mul,Set.preimage_ofPred_eq] using h.capped_small b hb hε 0

end ParticleReview.Growing
