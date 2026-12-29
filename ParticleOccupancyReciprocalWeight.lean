module

public import ParticleOccupancyReciprocalDrift
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Predictable exponential weights for reciprocal counts

At step i the weight for i+1 uses only the maxima through i. The resulting
multiple of the centered birth innovation integrates to zero on every
prefix event, retaining its probability in the initial bound. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Real
namespace ParticleReview.Shrinking.Reciprocal
variable {d : ℕ} {M : Model d} {n j k : ℕ} {a C m : ℝ} {E : Set (Noise M.toSamplerData n)}

def weight (M : Model d) (C : ℝ) (n j k : ℕ) (ω : Noise M.toSamplerData n) :=
  exp (((k:ℝ)-j) / population n - C * ∑ i ∈ Finset.Ico j k, currentMass M n ω i / population n)

private theorem weight_bound (hC : WalkBound M C) (j k : ℕ) (ω : Noise M.toSamplerData n) :
    weight M C n j k ω ≤ exp (((k:ℝ)-j) / population n) := by
  have hq (i) : 0 ≤ currentMass M n ω i :=
    measureReal_nonneg.trans (mass_live_le_currentMass M n ω i 0)
  exact exp_le_exp.mpr (sub_le_self _ (mul_nonneg hC.pos.le (Finset.sum_nonneg fun i _ =>
    div_nonneg (hq i) (by unfold population; positivity))))

private theorem weight_step (h : j ≤ k) (ω : Noise M.toSamplerData n) :
    weight M C n j (k+1) ω * exp (-((1 - C * currentMass M n ω k) / population n)) =
      weight M C n j k ω := by
  rw [weight,weight,Finset.sum_Ico_succ_top h,← exp_add]
  push_cast
  congr 1
  ring

private theorem deletion_mono (D : SamplerData d) (n : ℕ) {i k : ℕ} (h : i ≤ k) :
    deletionSigma D n i ≤ deletionSigma D n k := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (deletionSigma_le_completed_succ D n i).trans
    (((completedFiltration D n).mono h).trans (completed_le_deletionSigma D n k))

private theorem weight_meas (M : Model d) (C : ℝ) (n j : ℕ) {i k : ℕ} (h : i ≤ k+1) :
    Measurable[deletionSigma M.toSamplerData n k] (weight M C n j i) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n k
  refine (measurable_const.sub (Measurable.const_mul
    (Finset.measurable_fun_sum _ fun t ht => ?_) _)).exp
  exact ((measurable_currentMass_deletion M n t).mono
    (deletion_mono _ _ (Nat.le_of_lt_succ ((Finset.mem_Ico.mp ht).2.trans_le h))) le_rfl).div_const _

def process (M : Model d) (a C : ℝ) (n j k : ℕ) (ω : Noise M.toSamplerData n) :=
  weight M C n j k ω * value M a n k ω

theorem process_nonneg (M : Model d) (a C : ℝ) (n j k : ℕ) (ω : Noise M.toSamplerData n) :
    0 ≤ process M a C n j k ω :=
  mul_nonneg (exp_nonneg _) (value_bounds ..).1

theorem process_integrable (hC : WalkBound M C) (a : ℝ) (n j k : ℕ) :
    Integrable (process M a C n j k) (runLaw M.toSamplerData n) := by
  have hm := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  have h : Measurable (process M a C n j k) :=
    ((weight_meas M C n j (Nat.le_succ k)).mono hm le_rfl).mul
      ((measurable_value M a n k).mono hm le_rfl)
  apply Integrable.of_bound h.aestronglyMeasurable (exp (((k:ℝ)-j) / population n))
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_of_nonneg (process_nonneg ..)]
  exact (mul_le_of_le_one_right (exp_nonneg _) (value_bounds M a n k ω).2).trans
    (weight_bound hC j k ω)

private theorem process_step (hC : WalkBound M C) (hj : j ≤ k)
    (hE : MeasurableSet[deletionSigma M.toSamplerData n j] E)
    (hc : ∀ ω ∈ E, 2 ≤ strictCount M a n ω k) :
    (∫ ω in E, process M a C n j (k+1) ω ∂runLaw M.toSamplerData n) ≤
    ∫ ω in E, process M a C n j k ω ∂runLaw M.toSamplerData n := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let G := deletionSigma D n k
  let X := birthInnovation D n k (rankMark M a)
  let B (ω : Noise D n) := weight M C n j (k+1) ω *
    (value M a n k ω / max 1 (strictCount M a n ω k))
  have hm := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  have he : MeasurableSet[G] E := deletion_mono D n hj _ hE
  have hb : Measurable[G] B := by
    let : MeasurableSpace (Noise D n) := G
    exact (weight_meas M C n j le_rfl).mul ((measurable_value M a n k).div
      (measurable_const.max (measurable_strictCount_deletion M a n k)))
  have bb (ω) : ‖B ω‖ ≤ exp ((((k+1:ℕ):ℝ)-j) / population n) := by
    have hu := value_bounds M a n k ω
    have bw : 0 ≤ B ω := mul_nonneg (exp_nonneg _) (div_nonneg hu.1 (by positivity))
    rw [Real.norm_of_nonneg bw]
    exact (mul_le_of_le_one_right (exp_nonneg _)
      ((div_le_self hu.1 (le_max_left ..)).trans hu.2)).trans (weight_bound hC j (k+1) ω)
  have hx : Integrable X μ := integrable_birthInnovation D n k _ (rankMark_measurable M a)
    ⟨1,rankMark_bound M a⟩
  have hi : Integrable (B*X) μ := hx.bdd_mul (hb.mono hm le_rfl).aestronglyMeasurable
    (ae_of_all _ bb)
  have hz : μ[B*X | G] =ᵐ[μ] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left hb.stronglyMeasurable hi hx).trans ?_
    filter_upwards [condExp_birthInnovation_deletion D n k _ (rankMark_measurable M a)
      ⟨1,rankMark_bound M a⟩] with ω hω
    exact mul_eq_zero_of_right _ hω
  have hz' : (∫ ω in E, (B*X) ω ∂μ) = 0 := by
    rw [← setIntegral_condExp hm hi he,integral_congr_ae (ae_restrict_of_ae hz)]
    simp
  have hi' := (process_integrable hC a n j (k+1)).integrableOn (s := E)
  rw [← add_zero (∫ ω in E, process M a C n j (k+1) ω ∂runLaw M.toSamplerData n),← hz',
    ← integral_add hi' hi.integrableOn]
  apply integral_mono_ae (hi'.add hi.integrableOn) (process_integrable hC a n j k).integrableOn
  filter_upwards [ae_restrict_mem (hm _ he)] with ω hω
  have hw : 0 ≤ weight M C n j (k+1) ω := exp_nonneg _
  have hu := mul_le_mul_of_nonneg_left (step hC (hc ω hω)) hw
  rw [mul_add,mul_left_comm (weight ..) (value ..),weight_step hj,mul_comm (value ..)] at hu
  simpa only [Pi.mul_apply,Pi.add_apply,B,X,process,mul_assoc] using hu

theorem process_integral (hC : WalkBound M C) (hj : j ≤ k) (hm : 2 ≤ m)
    (hE : MeasurableSet[deletionSigma M.toSamplerData n j] E)
    (hc : ∀ ω ∈ E, m ≤ strictCount M a n ω j) :
    (∫ ω in E, process M a C n j k ω ∂runLaw M.toSamplerData n) ≤
      (runLaw M.toSamplerData n).real E * (1 / (m-1)) := by
  induction k, hj using Nat.le_induction with
  | base =>
    have he := ((deletionSigma_le_completed_succ M.toSamplerData n j).trans
      ((completedFiltration M.toSamplerData n).le _)) _ hE
    rw [← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae (process_integrable hC a n j j).integrableOn (integrable_const _)
    filter_upwards [ae_restrict_mem he] with ω hω
    simp only [process,weight,sub_self,zero_div,Finset.Ico_self,Finset.sum_empty,
      mul_zero,exp_zero,one_mul,value]
    split
    · exact one_div_le_one_div_of_le (by linarith) ((sub_le_sub (hc ω hω) le_rfl).trans
        (le_max_right ..))
    exact one_div_nonneg.mpr (by linarith)
  | succ i hji ih =>
    exact (process_step hC hji hE fun ω hω =>
      hm.trans ((hc ω hω).trans (strictCount_mono M a n ω hji))).trans ih

end ParticleReview.Shrinking.Reciprocal
