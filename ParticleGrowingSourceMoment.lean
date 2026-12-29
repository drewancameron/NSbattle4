module

public import ParticleGrowingSourceTail
public import SourceHigherMoments

/-! # G4.15 for finite families on ordered schedules -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- G4.15 for the maximum over completed batches under the sampler row law.
The argument applies to every positive integer order, including all positive
even orders used for the residual estimates. -/
theorem sourceMaximum_family_max_lp (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (k : Width n) (hk : fraction k ≤ 1/2) {H : ℝ} (hH : 0 ≤ H)
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    {B σ : ℝ} (hb : ∀ i z, |f i z| ≤ B) (hσ : ∀ i, lpNorm (f i) 2 M.prior ≤ σ)
    (p : ℕ) (hp : 0 < p) :
    let h := log (3*(Fintype.card ι : ℝ))
    let X (ω : Noise M k) := Finset.univ.sup' Finset.univ_nonempty
      (fun i => sourceMaximum S k H (f i) ω)
    MemLp X p (runLaw M k) ∧ lpNorm X p (runLaw M k) ≤
      sourceConstant M H * (σ * sqrt (h+p) + B*(h+p)/sqrt (population n)) := by
  classical
  intro h X
  let κ := sourceConstant M H
  let Z i := sourceMaximum S k H (f i)
  let μ := runLaw M k
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb (Classical.arbitrary ι) 0)
  have hσ₀ : 0 ≤ σ := lpNorm_nonneg.trans (hσ (Classical.arbitrary ι))
  have hκ : 0 ≤ κ := sourceConstant_nonneg M H
  have hm (i) : Measurable (Z i) := measurable_sourceMaximum S k H (hf i) (hb i)
  have hXm : Measurable X := by
    convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hm i) using 1
    ext ω
    exact (Finset.sup'_apply Finset.univ_nonempty Z ω).symm
  have hXn (ω) : 0 ≤ X ω := Finset.le_sup'_of_le _ (Finset.mem_univ (Classical.arbitrary ι))
    (sourceMaximum_nonneg S k H _ ω)
  have ht (i) (x : ℝ) (hx : 0 ≤ x) :
      μ.real {ω | κ*σ*sqrt x+(κ*B/sqrt (population n))*x < Z i ω} ≤ exp (-x)*3 := by
    apply (measureReal_mono (μ := μ) ?_).trans (sourceMaximum_tail S hInv k hk hH (hf i) (hb i) hx)
    intro ω hω
    change κ*(sqrt (∫ z, (f i z)^2 ∂M.prior) * sqrt x + B*x/sqrt (population n)) < Z i ω
    rw [← lpNorm_two_sq_eq_integral_sq _ (hf i),Real.sqrt_sq lpNorm_nonneg]
    refine lt_of_le_of_lt ?_ hω
    calc
      _ ≤ κ*(σ*sqrt x+B*x/sqrt (population n)) := by gcongr; exact hσ i
      _ = _ := by ring
  obtain ⟨A,E,hA,hE,he,htail⟩ := bernstein_family_affine_tail Z (mul_nonneg hκ hσ₀)
    (div_nonneg (mul_nonneg hκ hB) (sqrt_nonneg _)) ht (show 0 < (p:ℝ) by exact_mod_cast hp)
  obtain ⟨hL,hLp⟩ := lpNorm_le_add_mul_nat_of_exp_tail p hp hXm hXn hA hE htail
  refine ⟨hL,hLp.trans (he.trans ?_).le⟩
  change κ*σ*sqrt (h+p)+(κ*B/sqrt (population n))*(h+p) = _
  ring

end ParticleReview.Growing
