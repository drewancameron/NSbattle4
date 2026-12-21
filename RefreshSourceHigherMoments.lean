module

public import RefreshSourceConcentration
public import SourceHigherMoments

/-! # G4.15 for finite families on ordered schedules -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- G4.15 for the actual initial-plus-birth polygon under the sampler row law.
The argument applies to every positive integer order, including all positive
even orders used for the residual estimates. -/
theorem interpolatedSource_family_max_lp (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    {B σ : ℝ} (hb : ∀ i z, |f i z| ≤ B) (hσ : ∀ i, lpNorm (f i) 2 M.prior ≤ σ)
    (p : ℕ) (hp : 0 < p) :
    let h := log (3*(Fintype.card ι : ℝ))
    let X (ω : Noise M.toSamplerData n) := Finset.univ.sup' Finset.univ_nonempty
      (fun i => supError H (S.interpolatedSource n (f i)) ω)
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      sourceConcentrationConstant M H * (σ * sqrt (h+p) + B*(h+p)/sqrt (population n)) := by
  classical
  intro h X
  let κ := sourceConcentrationConstant M H
  let Z i := supError H (S.interpolatedSource n (f i))
  let μ := runLaw M.toSamplerData n
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb (Classical.arbitrary ι) 0)
  have hσ₀ : 0 ≤ σ := lpNorm_nonneg.trans (hσ (Classical.arbitrary ι))
  have hκ : 0 ≤ κ := sourceConcentrationConstant_nonneg M hH
  have hm (i) : Measurable (Z i) := S.measurable_interpolatedSource_sup n hH (hf i) (hb i)
  have hXm : Measurable X := by
    convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hm i) using 1
    ext ω
    exact (Finset.sup'_apply Finset.univ_nonempty Z ω).symm
  have hXn (ω) : 0 ≤ X ω := Finset.le_sup'_of_le _ (Finset.mem_univ (Classical.arbitrary ι))
    (Real.iSup_nonneg fun _ => abs_nonneg _)
  have ht (i) (x : ℝ) (hx : 0 ≤ x) :
      μ.real {ω | κ*σ*sqrt x+(κ*B/sqrt (population n))*x < Z i ω} ≤ exp (-x)*3 := by
    apply (measureReal_mono (μ := μ) ?_).trans (S.interpolatedSource_tail hInv n hH (hf i) (hb i) hx)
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

end NestedSampling.RefreshSchedule
