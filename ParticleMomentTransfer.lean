module

public import ParticleRowL2
import all SimplexL2

/-! # Transferring first and mixed second moments by row L² comparisons -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d}
  {X Y A B : (n : ℕ) → Noise M.toSamplerData n → ℝ}

theorem RowL2.tendsto_cross (hx : RowL2 M X)
    (hy : ∀ n, MemLp (Y n) 2 (runLaw M.toSamplerData n))
    {c : ℝ} (hl : Tendsto (fun n => lpNorm (Y n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 c)) :
    Tendsto (fun n => ∫ ω, X n ω * Y n ω ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero (fun _ => abs_nonneg _) ?_ (by simpa using hx.2.mul hl)
  intro n
  refine abs_le.mpr ⟨?_, integral_mul_le_lpNorm_two (hx.1 n) (hy n)⟩
  have h := integral_mul_le_lpNorm_two (hx.1 n).neg (hy n)
  simpa only [Pi.neg_apply,neg_mul,integral_neg,lpNorm_neg,neg_le] using h

theorem RowL2.mean (hx : RowL2 M (fun n ω => X n ω - A n ω))
    (ha : ∀ n, MemLp (A n) 2 (runLaw M.toSamplerData n))
    (hz : ∀ n, (∫ ω, A n ω ∂runLaw M.toSamplerData n) = 0) :
    Tendsto (fun n => ∫ ω, X n ω ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  have h := hx.tendsto_cross (Y := fun _ _ => 1) (fun _ => memLp_const _)
    (c := 1) (by simp)
  apply h.congr
  intro n
  have hi := ((hx.1 n).add (ha n)).integrable (by norm_num)
  simp only [Pi.add_def, sub_add_cancel] at hi
  simp only [mul_one, integral_sub hi ((ha n).integrable (by norm_num)), hz, sub_zero]

/-- The two coordinates need only an L² approximation, even for the
off-diagonal moment. No fourth moment assumption on either error is used. -/
theorem RowL2.mixed (hx : RowL2 M (fun n ω => X n ω - A n ω))
    (hy : RowL2 M (fun n ω => Y n ω - B n ω))
    (ha : ∀ n, MemLp (A n) 2 (runLaw M.toSamplerData n))
    (hb : ∀ n, MemLp (B n) 2 (runLaw M.toSamplerData n))
    {a b c : ℝ}
    (hla : Tendsto (fun n => lpNorm (A n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 a))
    (hlb : Tendsto (fun n => lpNorm (B n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 b))
    (hl : Tendsto (fun n => ∫ ω, A n ω * B n ω ∂runLaw M.toSamplerData n) atTop (𝓝 c)) :
    Tendsto (fun n => ∫ ω, X n ω * Y n ω ∂runLaw M.toSamplerData n) atTop (𝓝 c) := by
  have h := ((hl.add (hx.tendsto_cross hb hlb)).add (hy.tendsto_cross ha hla)).add
    (hx.tendsto_cross hy.1 hy.2)
  rw [add_zero,add_zero,add_zero] at h
  apply h.congr
  intro n
  have i := (ha n).integrable_mul (hb n)
  have j := (hx.1 n).integrable_mul (hb n)
  have k := (hy.1 n).integrable_mul (ha n)
  have l := (hx.1 n).integrable_mul (hy.1 n)
  simp only [Pi.mul_def] at i j k l
  have ij := i.add j
  have ijk := ij.add k
  simp only [Pi.add_def] at ij ijk
  rw [← integral_add i j, ← integral_add ij k, ← integral_add ijk l]
  apply integral_congr_ae
  filter_upwards with ω
  ring

end ParticleReview
