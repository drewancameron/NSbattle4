module

public import ParticleRowL2

/-! # Removing the unit envelope in the strict hit comparison -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem UniformRowL2.const_mul_pos {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    {X : (n : ℕ) → Noise M.toSamplerData n → ℝ → ℝ} (hX : UniformRowL2 M B X) :
    UniformRowL2 M B (fun n ω b => c * X n ω b) := by
  let : Nonempty (ClockInterval B) := ⟨⟨0, le_rfl, hB⟩⟩
  constructor
  · intro n ω
    obtain ⟨D, hD⟩ := hX.1 n ω
    refine ⟨c * D, forall_mem_range.mpr fun b => ?_⟩
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hD (mem_range_self b)) hc.le
  · apply (hX.2.const_mul c).congr
    intro n ω
    simp only [supError, abs_mul, abs_of_pos hc]
    exact (OrderIso.mulLeft₀ c hc).map_ciSup (hX.1 n ω)

/-- Rescaling the mark changes only the conditional and unnormalised rows. -/
theorem hitError_const_mul (H : ℝ) (f : Point d → ℝ) (i : Fin 4) (c : ℝ) :
    hitError S H (fun x => c * f x) i =
      fun n ω b => (if i = 0 ∨ i = 1 then 1 else c) * hitError S H f i n ω b := by
  funext n ω b
  have hcut : cutTest M (r b) (fun x => c * f x) =
      fun x => c * cutTest M (r b) f x := by
    funext x
    by_cases h : M.mass x < r b <;> simp [cutTest,h]
  have hm : fluidLiveMean M b (fun x => c * f x) = c * fluidLiveMean M b f := by
    rw [fluidLiveMean, hcut, integral_const_mul, fluidLiveMean, mul_div_assoc]
  have hl (j : ℕ) : S.liveMean n ω j (fun x => c * f x) = c * S.liveMean n ω j f := by
    rw [RefreshSchedule.liveMean, ← Finset.mul_sum, RefreshSchedule.liveMean, mul_div_assoc]
  simp only [hitError, hm, hl, hcut, S.centeredRecord_mul]
  by_cases h0 : i = 0
  · simp [h0]
  by_cases h1 : i = 1
  · simp [h1]
  simp only [h0, h1, false_or, ite_false]
  split <;> ring

theorem hitComparison_of_unit
    (hu : S.Reversible → ∀ B H : ℝ, 0 ≤ B → B < H →
      ∀ f : Point d → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
        ∀ i : Fin 4, UniformRowL2 M B (hitError S H f i)) :
    HitComparison S := by
  rintro hrev B H hB hBH f hf ⟨C,hC⟩ i
  have hc := (abs_nonneg _).trans (hC 0)
  have hc' : 0 < C + 1 := by positivity
  let g := fun x => f x / (C+1)
  have hg : Measurable g := hf.div_const _
  have bg (x) : |g x| ≤ 1 := by
    unfold g
    rw [abs_div, abs_of_pos hc', div_le_one hc']
    exact (hC _).trans (le_add_of_nonneg_right zero_le_one)
  have he : f = fun x => (C+1) * g x := funext fun _ => (mul_div_cancel₀ _ hc'.ne').symm
  rw [he, hitError_const_mul]
  exact (hu hrev B H hB hBH g hg bg i).const_mul_pos hB (by split <;> positivity)

end ParticleReview
