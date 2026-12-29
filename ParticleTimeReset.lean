module

public import ParticleTimeVolumePrep
import all ParticleTimeVolumePrep
import all ParticleTimeFreeBlock
import all ParticleTimeFreePhase
import RecordTies
import CutoffDynamics

/-! # Recovering one physical site from a highest label

The two preparatory populations preserve the tracked likelihood even if
the tracked label itself is deleted. On the single full-probability event
for all historical records, ties in likelihood then identify the original
site. The probability estimate applies to any completed prefix on which
the specified label attains the maximum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem reset_likelihood {ε : ℝ} (n : ℕ) (i : Label n)
    (ω : Noise M.toSamplerData n) (j k : ℕ) (hb : ∀ t < k, freeBirth M ε n i ω j t) :
    M.likelihood (live M.toSamplerData n ω (j+k) i) =
      M.likelihood (live M.toSamplerData n ω j i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Eq.trans ?_ (ih (fun t ht => hb t (Nat.lt_succ_of_lt ht)))
    let D := M.toSamplerData
    let l := j+k
    let v := victim D (live D n ω l) (ω.2 l).1
    change M.likelihood (live D n ω (l+1) i) = M.likelihood (live D n ω l i)
    by_cases h : i = v
    · have hu : M.likelihood (birth D n ω (l+1)) ≤ M.likelihood (live D n ω l i) := by
        have hstep := hb k k.lt_succ_self
        unfold freeBirth freeTarget at hstep
        dsimp only at hstep
        split at hstep
        · split at hstep
          · exact hstep
          · exact hstep.2.1
        · split at hstep
          · exact Eq.le hstep
          · exact (congrArg M.likelihood (show birth D n ω (l+1) = live D n ω l i from hstep)).le
      rw [h] at hu ⊢
      rw [live,Function.update_self]
      exact le_antisymm hu (likelihood_deleted_le_birth D n ω l)
    rw [live,Function.update_of_ne h]

/-- All locations coincide with the original tracked site after the two
phases, on a single event valid for every prefix and every highest label. -/
theorem ae_time_reset (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ (ε : ℝ), ε ≤ 1/2 → ∀ (j : ℕ) (i : Label n),
      wideBest M n i ω j → (∀ t < n+2+(n+2), freeBirth M ε n i ω j t) → ∀ a,
      live M.toSamplerData n ω (j+(n+2+(n+2))) a = live M.toSamplerData n ω j i := by
  filter_upwards [ae_injOn_mass_recordedSites M n] with ω hinj
  intro ε hε j i hi hb a
  let D := M.toSamplerData
  let k := n+2+(n+2)
  have hmono : Monotone (recordedSites D n ω) := by
    apply monotone_nat_of_le_succ
    intro l
    rw [recordedSites_succ]
    exact subset_insert ..
  have ht := (free_path M hε n i ω j k hi hb).2.2 le_rfl
  have he := (ht a).trans (reset_likelihood M n i ω j k hb)
  refine hinj (j+k) (live_mem_recordedSites D n ω (j+k) a)
    (hmono (Nat.le_add_right j k) (live_mem_recordedSites D n ω j i)) ?_
  apply le_antisymm <;> apply le_of_not_gt
  · exact fun h => ((M.likelihood_lt_iff_mass_lt _ _).mpr h).ne he
  · exact fun h => ((M.likelihood_lt_iff_mass_lt _ _).mpr h).ne he.symm

/-- The factorial gain holds jointly with the successful sequence of births
and exact equality of all final positions to the original highest site. -/
theorem time_reset_births :
    ∃ ε b : ℝ, ε ≤ 1/2 ∧ b ∈ Ioc (0:ℝ) 1 ∧ ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ (j : ℕ) (i : Label n) (A : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n j] A →
      (∀ ω ∈ A, j < stopIndex M.toSamplerData n ω δ) → (∀ ω ∈ A, wideBest M n i ω j) →
      (((n+2).factorial:ℝ)*(b/(2*population n))^(n+2))^2 * (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (A ∩ {ω |
        (∀ t < n+2+(n+2), freeBirth M ε n i ω j t) ∧
        ∀ a, live M.toSamplerData n ω (j+(n+2+(n+2))) a = live M.toSamplerData n ω j i}) := by
  obtain ⟨ε,b,hε,hb,hk⟩ := free_kernel_half M
  refine ⟨ε,b,hε,⟨hb.1,hb.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩,?_⟩
  intro n δ hδ j i A hA hs hi
  have h₀ : A ∩ freeBlock M ε n j i 0 δ = A := inter_eq_self_of_subset_left
    (fun ω h => ⟨⟨hs ω h,hi ω h⟩,fun _ ht => False.elim (Nat.not_lt_zero _ ht)⟩)
  have h₁ := volume_phase M hε hb hk hδ n j i A hA 0 (Or.inl rfl) (n+2) le_rfl
  have h₂ := volume_phase M hε hb hk hδ n j i A hA (n+2) (Or.inr rfl) (n+2) le_rfl
  rw [zero_add,h₀] at h₁
  rw [sq,mul_assoc]
  have hb0 := hb.1
  refine ((mul_le_mul_of_nonneg_left h₁ (by unfold population; positivity)).trans h₂).trans ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_time_reset M n] with ω hω
  intro hw
  exact ⟨hw.1,hw.2.2,hω ε hε j i (hi ω hw.1) hw.2.2⟩

/-- No additional uniqueness assumption is needed for the tracked maximum. -/
theorem time_reset :
    ∃ b ∈ Ioc (0:ℝ) 1, ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ (j : ℕ) (i : Label n) (A : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n j] A →
      (∀ ω ∈ A, j < stopIndex M.toSamplerData n ω δ) → (∀ ω ∈ A, wideBest M n i ω j) →
      (((n+2).factorial:ℝ)*(b/(2*population n))^(n+2))^2 * (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (A ∩ {ω | ∀ a,
        live M.toSamplerData n ω (j+(n+2+(n+2))) a = live M.toSamplerData n ω j i}) := by
  obtain ⟨ε,b,_,hb,h⟩ := time_reset_births M
  refine ⟨b,hb,?_⟩
  intro n δ hδ j i A hA hs hi
  exact (h n hδ j i A hA hs hi).trans (measureReal_mono (fun _ hw => ⟨hw.1,hw.2.2⟩))

end ParticleReview.Shrinking
