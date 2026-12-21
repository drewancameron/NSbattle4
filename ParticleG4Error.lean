module

public import ParticleG4Moments
public import ParticleFamilyError
import SimplexL2

/-! # G4. Cell errors for a deterministic sequence of reset indices

Sum over the reset cloud and later births. The envelope also charges
pre-reset draws to their seed slots. The weights
can vary with the event, subject only to a bound by the size of the family.
The final envelope needs a second moment of the cutoff and a fourth moment
of the cumulative family sizes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d}

variable (S : RefreshSchedule M) {t : ℝ}

def resetEnvelope (H : ℝ) (p n b : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (∑ a, resetRecordCount S n b (completed n H) a ω ^ p) / population n

theorem resetEnvelope_nonneg (H : ℝ) (p n b : ℕ) (ω : Noise M.toSamplerData n) :
    0 ≤ resetEnvelope S H p n b ω :=
  div_nonneg (Finset.sum_nonneg fun a _ => pow_nonneg
    (zero_le_one.trans (resetRecordCount_bounds S n b _ a ω).1) p) (by unfold population; positivity)

theorem resetSmall_envelope (hrev : S.Reversible) (ht : 0 ≤ t) (b : ℕ → ℕ) (A : ℝ) :
    FamilySmall M (fun n ω => A * familyRadius S t n ω * resetEnvelope S t 2 n (b n) ω) := by
  obtain ⟨K,hK,hQ⟩ := S.scaledCurrentCutoff_moments_order hrev 2 (by decide) ht
  let Q n := S.scaledCurrentCutoffSup n t
  let E n := resetEnvelope S t 2 n (b n)
  let Z n ω := (1 + (Q n ω)^2 + (E n ω)^2)
  have hq (n) : MemLp (Q n) 2 (runLaw M.toSamplerData n) := by simpa using (hQ n).1
  have hi (n) : Integrable (fun ω => Q n ω ^ 2) (runLaw M.toSamplerData n) := by
    simp only [sq]
    exact (hq n).integrable_mul (hq n)
  have he (n) : Integrable (fun ω => E n ω ^ 2) (runLaw M.toSamplerData n) :=
    (resetRecordCount_average_pow S ht 2 2 n (b n)).1
  have hz (n) : Integrable (Z n) (runLaw M.toSamplerData n) :=
    ((integrable_const _).add (hi n)).add (he n)
  refine ⟨fun n ω => |A| * Z n ω / Real.sqrt (population n),
    fun n => ((hz n).const_mul _).div_const _,?_,?_⟩
  · have hpop : Tendsto population atTop atTop :=
      tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
    have hlim := (Real.tendsto_sqrt_atTop.comp hpop).const_div_atTop
      (|A| * (1 + K^2 + Real.exp (2*t*(2^(2*2:ℕ)-1))))
    refine squeeze_zero (fun _ => integral_nonneg fun _ => by dsimp [Z]; positivity)
      (fun n => ?_) hlim
    rw [integral_div,integral_const_mul]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (Real.sqrt_nonneg _)
    unfold Z
    have hi' : Integrable (fun ω => 1 + Q n ω ^ 2) (runLaw M.toSamplerData n) := (integrable_const _).add (hi n)
    rw [integral_add hi' (he n),
      integral_add (integrable_const _) (hi n),integral_const,probReal_univ,one_smul,
      ← lpNorm_two_sq_eq_integral_sq _ (show Measurable (Q n) from S.measurable_scaledCurrentCutoffSup n ht)]
    exact add_le_add (add_le_add le_rfl (pow_le_pow_left₀ lpNorm_nonneg
      (by simpa using (hQ n).2.1 : lpNorm (Q n) 2 (runLaw M.toSamplerData n) ≤ K) 2))
        (resetRecordCount_average_pow S ht 2 2 n (b n)).2
  · intro n ω
    change |A * ((1 + Q n ω) / Real.sqrt (population n)) * E n ω| ≤ _
    rw [← mul_div_assoc,div_mul_eq_mul_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),
      mul_assoc,abs_mul]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold Z
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Q n ω - E n ω),sq_nonneg (Q n ω + E n ω),
      sq_nonneg (1 - E n ω),sq_nonneg (1 + E n ω)]

theorem resetSmall_mesh (ht : 0 ≤ t) (b : ℕ → ℕ) (A : ℝ) :
    FamilySmall M (fun n ω => A / population n * resetEnvelope S t 2 n (b n) ω) := by
  have hpop : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hi (n) := resetRecordCount_average_moments S ht 2 n (b n)
  refine ⟨fun n ω => (|A| / population n) * resetEnvelope S t 2 n (b n) ω,
    fun n => (hi n).1.const_mul _,?_,?_⟩
  · have hlim := (hpop.const_div_atTop |A|).mul_const (Real.exp (2*t*(2^(2:ℕ)-1)))
    rw [zero_mul] at hlim
    refine squeeze_zero (fun n => integral_nonneg fun ω => mul_nonneg
      (by unfold population; positivity) (resetEnvelope_nonneg ..)) (fun n => ?_) hlim
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hi n).2 (by unfold population; positivity)
  · intro n ω
    rw [abs_mul,abs_div,abs_of_nonneg (by unfold population; positivity : 0 ≤ population n),
      abs_of_nonneg (resetEnvelope_nonneg ..)]

end ParticleReview
