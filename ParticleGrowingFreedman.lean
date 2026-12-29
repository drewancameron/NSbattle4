module

public import ParticleGrowingSource
public import ParticleGrowingBernstein
import all RefreshSourceConcentration
public import SourceConcentration

/-! # Maximal source inequality at completed batches

G3.12–13 with a given normalized variance budget. Tick J K in the
Bernstein process includes exactly J batches of width K. The initial
term is compensated by N times the prior variance. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n)

theorem prediction_neg (X : Label n → Point d) (o : OrderCode n) (f : Point d → ℝ) :
    prediction S k X o (-f) = -prediction S k X o f := by
  simp only [prediction, Pi.neg_apply, integral_neg]

theorem sourceNumerator_neg (f : Point d → ℝ) (j : ℕ) (ω : Noise M k) :
    sourceNumerator S k (-f) j ω = -sourceNumerator S k f j ω := by
  simp only [sourceNumerator, Pi.neg_apply, integral_neg, innovation, prediction_neg]
  simp only [show ∀ a b : ℝ, -a - -b = -(a-b) by intros; ring, Finset.sum_neg_distrib, neg_add]

theorem sourceVarianceProxy_neg (J : ℕ) (f : Point d → ℝ) (ω : Noise M k) :
    sourceVarianceProxy S k J (-f) ω = sourceVarianceProxy S k J f ω := by
  simp [sourceVarianceProxy, variance_neg, birthPredictableCov, prediction_neg]

private theorem sourceVarianceProxy_mono_ae {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) :
    ∀ᵐ ω ∂runLaw M k, Monotone (fun j => sourceVarianceProxy S k j f ω) := by
  let μ := runLaw M k
  have hcov (j) : ∀ᵐ ω ∂μ, 0 ≤ birthPredictableCov S k j f f ω := by
    have he := condExp_innovation_cov S k j 0 (f := f) (g := f) ⟨hf,B,hb⟩ ⟨hf,B,hb⟩
    have hn := condExp_nonneg (m := childFiltration M k (childIndex k j 0))
      (ae_of_all μ fun ω => mul_self_nonneg (innovation S k j 0 f ω))
    filter_upwards [he,hn] with ω h h' using h ▸ h'
  filter_upwards [ae_all_iff.mpr hcov] with ω hω
  apply monotone_nat_of_le_succ
  intro j
  simp only [sourceVarianceProxy, Finset.sum_range_succ]
  gcongr
  · unfold population; positivity
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hω j))

theorem sourceBernsteinProcess_eq (f : Point d → ℝ) (θ B : ℝ) (j : ℕ) (ω : Noise M k) :
    sourceBernsteinProcess S k f θ B (j * width k) ω = exp (θ * sourceNumerator S k f j ω -
      bernsteinCoeff θ B * (population n * sourceVarianceProxy S k j f ω)) := by
  have hN : 0 < population n := by unfold population; positivity
  unfold sourceBernsteinProcess sourceVarianceProxy sourceNumerator
  congr 1
  rw [sum_childIndex k]
  simp only [childInnovation_index, batchIndex_childIndex, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Label, Slot, Fintype.card_fin,nsmul_eq_mul]
  dsimp only [population, width] at *
  push_cast
  field_simp
  ring

/-- The unscaled compensated source has the G3.13 one-sided bound, uniformly
over the completed batches up to and including J. -/
theorem sourceNumerator_freedman_child (J : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    (runLaw M k).real {ω | sourceVarianceProxy S k J f ω ≤ v ∧
      ∃ j ≤ J, Real.sqrt (2*(population n*v)*x)+4*B*x ≤ sourceNumerator S k f j ω} ≤
    exp (-x) := by
  let μ := runLaw M k
  let N := population n
  let a := Real.sqrt (2*(N*v)*x)+4*B*x
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  obtain ⟨θ,hθ,hs,ha⟩ := RefreshSchedule.bernstein_tilt (v := N*v) (b := 2*B)
    (mul_pos hN hv) (by positivity) hx
  change x ≤ θ*(Real.sqrt (2*(N*v)*x)+2*(2*B)*x) - bernsteinCoeff θ B * (N*v) at ha
  rw [show 2*(2*B)=4*B by ring] at ha
  have hc : 0 ≤ bernsteinCoeff θ B := div_nonneg (sq_nonneg _) (by linarith)
  let hit := {ω | ∃ q ≤ J * width k, exp x ≤ sourceBernsteinProcess S k f θ B q ω}
  have hsub : ∀ᵐ ω ∂μ, (sourceVarianceProxy S k J f ω ≤ v ∧
      ∃ j ≤ J, a ≤ sourceNumerator S k f j ω) → ω ∈ hit := by
    filter_upwards [sourceVarianceProxy_mono_ae S k hf hb] with ω hmono
    rintro ⟨hvar,j,hj,hcross⟩
    refine ⟨j * width k, Nat.mul_le_mul_right _ hj, ?_⟩
    rw [sourceBernsteinProcess_eq]
    apply exp_le_exp.mpr
    exact ha.trans (sub_le_sub (mul_le_mul_of_nonneg_left hcross hθ)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hmono hj).trans hvar) hN.le) hc))
  have htail := sourceBernsteinProcess_crossing S k hf hb hθ hs (J * width k) (exp_pos x).le
  apply (ENNReal.toReal_mono (measure_ne_top μ hit) (measure_mono_ae hsub)).trans
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos x),mul_comm]
  exact htail

/-- A weaker bound with the common 8Bx correction for the maximum over both signs. -/
theorem sourceNumerator_freedman (J : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    (runLaw M k).real {ω | sourceVarianceProxy S k J f ω ≤ v ∧
      ∃ j ≤ J, Real.sqrt (2*(population n*v)*x)+8*B*x ≤ sourceNumerator S k f j ω} ≤
    exp (-x) := by
  refine (measureReal_mono ?_).trans (sourceNumerator_freedman_child S k J hf hb hv hx)
  rintro ω ⟨hvar,j,hj,hcross⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  exact ⟨hvar,j,hj,le_trans (by gcongr; norm_num) hcross⟩

end ParticleReview.Growing
