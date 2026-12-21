module

public import ParticleFamilyRecord
public import ParticleFamilyCell
import SimplexL2

/-! # Summing the cell errors over the actual families

First sum at each occurrence in the terminal historical record. The weights
can vary with the event, subject only to a bound by the size of the family.
The final envelope needs a second moment of the cutoff and a fourth moment
of the cumulative family sizes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d}

/-- An integrable majorant allows the intermediate deterministic bounds to
be used without imposing any extra joint measurability in the terminal times. -/
def FamilySmall (M : Model d) (X : ∀ n, Noise M.toSamplerData n → ℝ) : Prop :=
  ∃ Z : ∀ n, Noise M.toSamplerData n → ℝ,
    (∀ n, Integrable (Z n) (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => ∫ ω, Z n ω ∂runLaw M.toSamplerData n) atTop (𝓝 0) ∧
    ∀ n ω, |X n ω| ≤ Z n ω

namespace FamilySmall
variable {X Y : ∀ n, Noise M.toSamplerData n → ℝ}

theorem of_limit (hi : ∀ n, Integrable (X n) (runLaw M.toSamplerData n))
    (hl : Tendsto (fun n => ∫ ω, |X n ω| ∂runLaw M.toSamplerData n) atTop (𝓝 0)) :
    FamilySmall M X := ⟨fun n ω => |X n ω|,fun n => (hi n).abs,hl,fun _ _ => le_rfl⟩

theorem tendsto (h : FamilySmall M X) (hi : ∀ n, Integrable (X n) (runLaw M.toSamplerData n)) :
    Tendsto (fun n => ∫ ω, |X n ω| ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  obtain ⟨Z,hZ,hl,hb⟩ := h
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => integral_mono (hi n).abs (hZ n) (hb n)) hl

theorem add (hx : FamilySmall M X) (hy : FamilySmall M Y) :
    FamilySmall M (fun n ω => X n ω + Y n ω) := by
  obtain ⟨Z,hZ,hl,hb⟩ := hx
  obtain ⟨W,hW,hl',hb'⟩ := hy
  refine ⟨fun n ω => Z n ω + W n ω,fun n => (hZ n).add (hW n),?_,
    fun n ω => (abs_add_le ..).trans (add_le_add (hb n ω) (hb' n ω))⟩
  simp_rw [integral_add (hZ _) (hW _)]
  simpa using hl.add hl'

theorem mono (hx : FamilySmall M X) (h : ∀ n ω, |Y n ω| ≤ X n ω) : FamilySmall M Y := by
  obtain ⟨Z,hZ,hl,hb⟩ := hx
  exact ⟨Z,hZ,hl,fun n ω => (h n ω).trans ((le_abs_self _).trans (hb n ω))⟩

theorem congr (hx : FamilySmall M X) (h : ∀ n ω, X n ω = Y n ω) : FamilySmall M Y :=
  (show X = Y from funext fun n => funext (h n)) ▸ hx

end FamilySmall

variable (S : RefreshSchedule M) {t B : ℝ} {U : ℝ → Point d → ℝ}

def familyRadius (t : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :=
  (1 + S.scaledCurrentCutoffSup n t ω) / Real.sqrt (population n)

theorem familyRadius_mesh (ht : 0 ≤ t) (n : ℕ) (ω : Noise M.toSamplerData n) :
    1 / population n ≤ familyRadius S t n ω := by
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hq := (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)).trans
    (S.le_scaledCurrentCutoffSup n ω (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩))
  have hs := Real.one_le_sqrt.mpr hN
  have hh : Real.sqrt (population n) ≤ population n := by
    nlinarith [Real.sq_sqrt (zero_le_one.trans hN)]
  exact (one_div_le_one_div_of_le (zero_lt_one.trans_le hs) hh).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hq) (Real.sqrt_nonneg _))

theorem familyRadius_cut (ht : 0 ≤ t) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) (hj : j < completed n t) :
    |S.currentMass n ω j - r (familyGrid n j)| ≤ familyRadius S t n ω := by
  have hN : 0 < population n := by unfold population; positivity
  have he : completed n (familyGrid n j) = j := by
    simp [completed,familyGrid,mul_div_cancel₀ _ hN.ne']
  have h := S.le_scaledCurrentCutoffSup n ω (familyGrid_mem ht hj.le)
  rw [he] at h
  exact (le_div_iff₀' (Real.sqrt_pos.mpr hN)).mpr (h.trans (le_add_of_nonneg_left zero_le_one))

theorem familySmall_envelope (hrev : S.Reversible) (ht : 0 ≤ t) (A : ℝ) :
    FamilySmall M (fun n ω => A * familyRadius S t n ω * familyEnvelope S t 2 n ω) := by
  obtain ⟨K,hK,hQ⟩ := S.scaledCurrentCutoff_moments_order hrev 2 (by decide) ht
  let Q n := S.scaledCurrentCutoffSup n t
  let E := familyEnvelope S t 2
  let Z n ω := (1 + (Q n ω)^2 + (E n ω)^2)
  have hq (n) : MemLp (Q n) 2 (runLaw M.toSamplerData n) := by simpa using (hQ n).1
  have hi (n) : Integrable (fun ω => Q n ω ^ 2) (runLaw M.toSamplerData n) := by
    simp only [sq]
    exact (hq n).integrable_mul (hq n)
  have he (n) : Integrable (fun ω => E n ω ^ 2) (runLaw M.toSamplerData n) :=
    (familyRecordCount_average_pow S ht 2 2 n).1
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
        (familyRecordCount_average_pow S ht 2 2 n).2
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

theorem familySmall_mesh (ht : 0 ≤ t) (A : ℝ) :
    FamilySmall M (fun n ω => A / population n * familyEnvelope S t 2 n ω) := by
  have hpop : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hi := familyRecordCount_average_moments S ht 2
  refine ⟨fun n ω => (|A| / population n) * familyEnvelope S t 2 n ω,
    fun n => (hi n).1.const_mul _,?_,?_⟩
  · have hlim := (hpop.const_div_atTop |A|).mul_const (Real.exp (2*t*(2^(2:ℕ)-1)))
    rw [zero_mul] at hlim
    refine squeeze_zero (fun n => integral_nonneg fun ω => mul_nonneg
      (by unfold population; positivity) (familyEnvelope_nonneg ..)) (fun n => ?_) hlim
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hi n).2 (by unfold population; positivity)
  · intro n ω
    rw [abs_mul,abs_div,abs_of_nonneg (by unfold population; positivity : 0 ≤ population n),
      abs_of_nonneg (familyEnvelope_nonneg ..)]

end ParticleReview
