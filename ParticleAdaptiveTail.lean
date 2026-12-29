module

public import ParticleAdaptiveVariance
public import ParticleAdaptiveBernstein
public import ParticleAdaptiveSource
import all RefreshSourceConcentration
public import SourceConcentration

/-! # The G3.13 two-sided source tail under a deterministic envelope -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

theorem predict_neg (n k : ℕ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) :
    S.predict n k (-f) ω = -S.predict n k f ω :=
  (S.select n k (S.live n ω k) (ω.2 k).1).survivorRefreshMean_neg _ _ f

private theorem sourceNumerator_neg (n : ℕ) (f : Point d → ℝ)
    (k : ℕ) (ω : Noise M.toSamplerData n) : S.sourceNumerator n (-f) k ω = -S.sourceNumerator n f k ω := by
  simp only [sourceNumerator,Pi.neg_apply,integral_neg,birthNoiseSum,birthInnovation,predict_neg]
  simp only [show ∀ a b : ℝ, -a - -b = -(a-b) by intros; ring,Finset.sum_neg_distrib,neg_add]

private theorem sourceVarianceProxy_neg (n J : ℕ) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) : S.sourceVarianceProxy n J (-f) ω = S.sourceVarianceProxy n J f ω := by
  simp [sourceVarianceProxy,variance_neg,birthPredictableCov,predict_neg]

private theorem sourceVarianceProxy_mono_ae (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, Monotone (fun k => S.sourceVarianceProxy n k f ω) := by
  let D := M.toSamplerData
  let μ := runLaw D n
  have hcov (j) : ∀ᵐ ω ∂μ, 0 ≤ S.birthPredictableCov n j f f ω := by
    have he := S.condExp_birthInnovation_mul n j f f hf hf ⟨B,hb⟩ ⟨B,hb⟩
    have hn := condExp_nonneg (m := deletionSigma D n j)
      (ae_of_all μ fun ω => mul_self_nonneg (S.birthInnovation n j f ω))
    filter_upwards [he,hn] with ω h h' using h ▸ h'
  filter_upwards [ae_all_iff.mpr hcov] with ω hω
  apply monotone_nat_of_le_succ
  intro k
  simp only [sourceVarianceProxy,Finset.sum_range_succ]
  gcongr
  · unfold population; positivity
  · exact le_add_of_nonneg_right (hω k)

private theorem sourceBernsteinProcess_eq (n : ℕ) (f : Point d → ℝ)
    (θ B : ℝ) (k : ℕ) (ω : Noise M.toSamplerData n) :
    S.sourceBernsteinProcess n f θ B k ω = exp (θ * S.sourceNumerator n f k ω -
      bernsteinCoeff θ B * (population n * S.sourceVarianceProxy n k f ω)) := by
  have hN : 0 < population n := by unfold population; positivity
  unfold sourceBernsteinProcess sourceVarianceProxy sourceNumerator birthNoiseSum
  congr 1
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum, Finset.sum_const,Finset.card_univ,
    Label,Fintype.card_fin,nsmul_eq_mul]
  dsimp only [population] at *
  push_cast
  field_simp
  ring

/-- One-sided maximal Freedman bound for the unscaled initial-plus-birth sum.
The variance budget is expressed in the normalized units of G3.12. -/
theorem sourceNumerator_freedman (n J : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    (runLaw M.toSamplerData n).real {ω | S.sourceVarianceProxy n J f ω ≤ v ∧
      ∃ j ≤ J, Real.sqrt (2*(population n*v)*x)+4*B*x ≤ S.sourceNumerator n f j ω} ≤
    exp (-x) := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let N := population n
  let a := Real.sqrt (2*(N*v)*x)+4*B*x
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  obtain ⟨θ,hθ,hs,ha⟩ := RefreshSchedule.bernstein_tilt (v := N*v) (b := 2*B) (mul_pos hN hv) (by positivity) hx
  change x ≤ θ*(Real.sqrt (2*(N*v)*x)+2*(2*B)*x) - bernsteinCoeff θ B * (N*v) at ha
  rw [show 2*(2*B)=4*B by ring] at ha
  have hc : 0 ≤ bernsteinCoeff θ B := div_nonneg (sq_nonneg _) (by linarith)
  let hit := {ω | ∃ j ≤ J, exp x ≤ S.sourceBernsteinProcess n f θ B j ω}
  have hsub : ∀ᵐ ω ∂μ, (S.sourceVarianceProxy n J f ω ≤ v ∧ ∃ j ≤ J, a ≤ S.sourceNumerator n f j ω) → ω ∈ hit := by
    filter_upwards [S.sourceVarianceProxy_mono_ae n hf hb] with ω hmono
    rintro ⟨hvar,k,hk,hcross⟩
    refine ⟨k,hk,?_⟩
    rw [sourceBernsteinProcess_eq]
    apply exp_le_exp.mpr
    exact ha.trans (sub_le_sub (mul_le_mul_of_nonneg_left hcross hθ)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hmono hk).trans hvar) hN.le) hc))
  have htail := S.sourceBernsteinProcess_crossing n hf hb hθ hs J (exp_pos x).le
  apply (ENNReal.toReal_mono (measure_ne_top μ hit) (measure_mono_ae hsub)).trans
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos x),mul_comm]
  exact htail

/-- A bound at the completed knots through the ceiling event controls the full polygon. -/
theorem source_sup_le_of_knots (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (f : Point d → ℝ) (ω : Noise M.toSamplerData n) {b : ℝ}
    (hb : ∀ j ≤ ⌈population n*H⌉₊, |S.sourceNumerator n f j ω| / Real.sqrt (population n) ≤ b) :
    supError H (S.interpolatedSource n f) ω ≤ b := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨i,j,a,ha,he⟩ := S.interpolatedSource_common_knots n H
  apply ciSup_le
  intro t
  change |S.interpolatedSource n f ω t| ≤ _
  rw [he]
  apply abs_convex_grid_le (ha t)
  all_goals rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]; exact hb _ (Nat.le_of_lt_succ (Fin.isLt _))

variable {S} in
def Envelope.sourceConstant {H : ℝ} (E : S.Envelope H) : ℝ :=
  let q := E.constant * (2*H+1) * E.L
  max (Real.sqrt (2*(1+2*q))) (Real.sqrt (2*q)+4)

variable {S} in
theorem Envelope.sourceConstant_nonneg {H : ℝ} (E : S.Envelope H) :
    0 ≤ E.sourceConstant := (sqrt_nonneg _).trans (le_max_left _ _)

/-- The adaptive interpolated source has the two-sided maximal G3.13 tail. The
exceptional variance event is counted once for both signs. -/
theorem interpolatedSource_tail {H : ℝ} (E : S.Envelope H)
    (n : ℕ) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) {x : ℝ} (hx : 0 ≤ x) :
    (runLaw M.toSamplerData n).real {ω | E.sourceConstant *
      (Real.sqrt (∫ z, f z^2 ∂M.prior) * Real.sqrt x + B*x / Real.sqrt (population n)) <
      supError H (S.interpolatedSource n f) ω} ≤ exp (-x)*3 := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let N := population n
  let J := ⌈N*H⌉₊
  let K := E.constant
  let q := K * (2*H+1) * E.L
  let P := ∫ z, f z^2 ∂M.prior
  let v := (1+2*q)*P + q*B^2*x/N
  let a := Real.sqrt (2*(N*v)*x)+4*B*x
  let b := E.sourceConstant * (Real.sqrt P * Real.sqrt x + B*x/Real.sqrt N)
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hP : 0 ≤ P := integral_nonneg fun _ => sq_nonneg _
  have hK : 0 < K := exp_pos _
  have := E.pos
  have hq : 0 < q := by dsimp only [q]; positivity
  have hB := (abs_nonneg _).trans (hb 0)
  rcases hx.eq_or_lt with rfl | hx
  · exact measureReal_le_one.trans (by norm_num)
  rcases hB.eq_or_lt with h0 | hB
  · subst B
    have hz : f = fun _ => 0 := funext fun z => abs_nonpos_iff.mp (hb z)
    subst f
    have : ∀ ω : Noise M.toSamplerData n, supError H (S.interpolatedSource n (fun _ => 0)) ω ≤ 0 :=
      fun ω => S.source_sup_le_of_knots n hH _ ω (fun j _ => by
        simp [sourceNumerator,birthNoiseSum,birthInnovation,predict_zero])
    have he : {ω : Noise M.toSamplerData n | E.sourceConstant * (Real.sqrt (∫ z, (0:ℝ)^2 ∂M.prior) *
        Real.sqrt x + 0*x/Real.sqrt (population n)) < supError H (S.interpolatedSource n (fun _ => 0)) ω} = ∅ := by
      ext ω; simp [(this ω).not_gt]
    rw [he,measureReal_empty]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hpos := S.sourceNumerator_freedman n J hf hb hv hx
  have hneg := S.sourceNumerator_freedman n J hf.neg (f := -f)
    (fun z => (abs_neg (f z)).le.trans (hb z)) hv hx
  simp only [sourceVarianceProxy_neg,sourceNumerator_neg] at hneg
  let posHit := {ω | S.sourceVarianceProxy n J f ω ≤ v ∧ ∃ j ≤ J, a ≤ S.sourceNumerator n f j ω}
  let negHit := {ω | S.sourceVarianceProxy n J f ω ≤ v ∧ ∃ j ≤ J, a ≤ -S.sourceNumerator n f j ω}
  let V := {ω | v < S.sourceVarianceProxy n J f ω}
  change μ.real posHit ≤ _ at hpos
  change μ.real negHit ≤ _ at hneg
  have hvar : μ.real V ≤ exp (-x) := by
    have h := S.sourceVarianceProxy_exponential_tail E n J hH le_rfl hf hb x
    dsimp only [V,v,q,K,P,μ,D,N]
    convert h using 3 with ω
    ring_nf
  have hba : a / Real.sqrt N ≤ b := RefreshSchedule.source_threshold_le hN hq.le hP hB.le hx.le
  have hsub : {ω | b < supError H (S.interpolatedSource n f) ω} ⊆ (posHit ∪ negHit) ∪ V := by
    intro ω hω
    by_cases hvω : v < S.sourceVarianceProxy n J f ω
    · exact Or.inr hvω
    apply Or.inl
    by_contra h
    apply (not_lt_of_ge (S.source_sup_le_of_knots n hH f ω ?_)) hω
    intro j hj
    have h₁ : ¬a ≤ S.sourceNumerator n f j ω := fun he => h (Or.inl ⟨le_of_not_gt hvω,j,hj,he⟩)
    have h₂ : ¬a ≤ -S.sourceNumerator n f j ω := fun he => h (Or.inr ⟨le_of_not_gt hvω,j,hj,he⟩)
    exact (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [lt_of_not_ge h₂],le_of_not_ge h₁⟩)
      (Real.sqrt_nonneg _)).trans hba
  apply (measureReal_mono (μ := μ) hsub).trans
  calc
    μ.real ((posHit ∪ negHit) ∪ V) ≤ μ.real (posHit ∪ negHit) + μ.real V := measureReal_union_le _ _
    _ ≤ (μ.real posHit + μ.real negHit) + μ.real V := add_le_add_left (measureReal_union_le posHit negHit) _
    _ ≤ exp (-x)*3 := by linarith

end ParticleReview.AdaptiveRule
