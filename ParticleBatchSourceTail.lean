module

public import ParticleBatchVariance
public import ParticleBatchBernstein
import all RefreshSourceConcentration
public import SourceConcentration

/-! # The G3.13 two-sided source tail for paired births through a fixed batch index -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem prediction_neg {n : ℕ} (X : Label (n+1) → Point d)
    (o : OrderCode (n+1)) (f : Point d → ℝ) :
    prediction S X o (-f) = -prediction S X o f :=
  RefreshSchedule.survivorRefreshMean_neg S (reduced M X o) (orderId n) f

private theorem sourceNumerator_neg (n : ℕ) (f : Point d → ℝ)
    (k : ℕ) (ω : Noise M n) : sourceNumerator S n (-f) k ω = -sourceNumerator S n f k ω := by
  simp only [sourceNumerator,Pi.neg_apply,integral_neg,innovation,prediction_neg, mul_neg]
  simp only [show ∀ a b c : ℝ, -a + -b - -c = -(a+b-c) by intros; ring,
    show ∀ a b : ℝ, -a - -b = -(a-b) by intros; ring,Finset.sum_neg_distrib,neg_add]

private theorem sourceVarianceProxy_neg (n J : ℕ) (f : Point d → ℝ)
    (ω : Noise M n) : sourceVarianceProxy S n J (-f) ω = sourceVarianceProxy S n J f ω := by
  simp [sourceVarianceProxy,variance_neg,birthPredictableCov,prediction_neg]

private theorem sourceVarianceProxy_mono_ae (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) :
    ∀ᵐ ω ∂runLaw M n, Monotone (fun k => sourceVarianceProxy S n k f ω) := by
  let μ := runLaw M n
  have hcov (j) : ∀ᵐ ω ∂μ, 0 ≤ birthPredictableCov S n j f f ω := by
    have he := condExp_innovation_cov S n j (f := f) (g := f) ⟨hf,B,hb⟩ ⟨hf,B,hb⟩
    have hn := condExp_nonneg (m := MeasurableSpace.comap (history M n j) inferInstance)
      (ae_of_all μ fun ω => mul_self_nonneg (innovation S n j f ω))
    filter_upwards [he,hn] with ω h h' using h ▸ h'
  filter_upwards [ae_all_iff.mpr hcov] with ω hω
  apply monotone_nat_of_le_succ
  intro k
  simp only [sourceVarianceProxy,Finset.sum_range_succ]
  gcongr
  · unfold population; positivity
  · exact le_add_of_nonneg_right (hω k)

private theorem sourceBernsteinProcess_eq (n : ℕ) (f : Point d → ℝ)
    (θ B : ℝ) (k : ℕ) (ω : Noise M n) :
    sourceBernsteinProcess S n f θ B k ω = exp (θ * sourceNumerator S n f k ω -
      bernsteinCoeff θ (2*B) * (population (n+1) * sourceVarianceProxy S n k f ω)) := by
  have hN : 0 < population (n+1) := by unfold population; positivity
  unfold sourceBernsteinProcess sourceVarianceProxy sourceNumerator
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
    (runLaw M n).real {ω | sourceVarianceProxy S n J f ω ≤ v ∧
      ∃ j ≤ J, Real.sqrt (2*(population (n+1)*v)*x)+8*B*x ≤ sourceNumerator S n f j ω} ≤
    exp (-x) := by
  let μ := runLaw M n
  let N := population (n+1)
  let a := Real.sqrt (2*(N*v)*x)+8*B*x
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  obtain ⟨θ,hθ,hs,ha⟩ := RefreshSchedule.bernstein_tilt (v := N*v) (b := 2*(2*B)) (mul_pos hN hv) (by positivity) hx
  change x ≤ θ*(Real.sqrt (2*(N*v)*x)+2*(2*(2*B))*x) - bernsteinCoeff θ (2*B) * (N*v) at ha
  rw [show 2*(2*(2*B))=8*B by ring] at ha
  have hc : 0 ≤ bernsteinCoeff θ (2*B) := div_nonneg (sq_nonneg _) (by linarith)
  let hit := {ω | ∃ j ≤ J, exp x ≤ sourceBernsteinProcess S n f θ B j ω}
  have hsub : ∀ᵐ ω ∂μ, (sourceVarianceProxy S n J f ω ≤ v ∧ ∃ j ≤ J, a ≤ sourceNumerator S n f j ω) → ω ∈ hit := by
    filter_upwards [sourceVarianceProxy_mono_ae S n hf hb] with ω hmono
    rintro ⟨hvar,k,hk,hcross⟩
    refine ⟨k,hk,?_⟩
    rw [sourceBernsteinProcess_eq]
    apply exp_le_exp.mpr
    exact ha.trans (sub_le_sub (mul_le_mul_of_nonneg_left hcross hθ)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hmono hk).trans hvar) hN.le) hc))
  have htail := sourceBernsteinProcess_crossing S n hf hb hθ (by linarith) J (exp_pos x).le
  apply (ENNReal.toReal_mono (measure_ne_top μ hit) (measure_mono_ae hsub)).trans
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos x),mul_comm]
  exact htail

/-- Keep initialization and every completed batch through the ceiling, with
the same root-population normalization at each index. -/
def sourceMaximum (n : ℕ) (H : ℝ) (f : Point d → ℝ) (ω : Noise M n) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (⌈population (n+1)*H⌉₊+1) =>
    |sourceNumerator S n f j.val ω| / sqrt (population (n+1)))

theorem sourceMaximum_nonneg (n : ℕ) (H : ℝ) (f : Point d → ℝ) (ω : Noise M n) :
    0 ≤ sourceMaximum S n H f ω :=
  Finset.le_sup'_of_le _ (Finset.mem_univ 0) (div_nonneg (abs_nonneg _) (sqrt_nonneg _))

theorem measurable_sourceMaximum (n : ℕ) (H : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) :
    Measurable (sourceMaximum S n H f) := by
  let g (j : Fin (⌈population (n+1)*H⌉₊+1)) (ω : Noise M n) :=
    |sourceNumerator S n f j.val ω| / sqrt (population (n+1))
  have hm (j) : Measurable (g j) := by
    simpa only [g, ← Real.norm_eq_abs] using
      (measurable_sourceNumerator S n hf hb j.val).norm.div_const (sqrt (population (n+1)))
  convert Finset.measurable_sup' Finset.univ_nonempty (fun j _ => hm j) using 1
  ext ω
  exact (Finset.sup'_apply Finset.univ_nonempty g ω).symm

theorem sourceNumerator_le_sourceMaximum (n : ℕ) {H : ℝ} (f : Point d → ℝ)
    (ω : Noise M n) {j : ℕ} (hj : j ≤ ⌈population (n+1)*H⌉₊) :
    |sourceNumerator S n f j ω| / sqrt (population (n+1)) ≤ sourceMaximum S n H f ω :=
  Finset.le_sup'_of_le _ (Finset.mem_univ ⟨j,Nat.lt_succ_of_le hj⟩) le_rfl

theorem sourceMaximum_le (n : ℕ) {H : ℝ} (f : Point d → ℝ) (ω : Noise M n) {b : ℝ}
    (hb : ∀ j ≤ ⌈population (n+1)*H⌉₊, |sourceNumerator S n f j ω| / sqrt (population (n+1)) ≤ b) :
    sourceMaximum S n H f ω ≤ b :=
  Finset.sup'_le _ _ fun j _ => hb _ (Nat.le_of_lt_succ j.isLt)

def sourceConstant (M : Model d) (H : ℝ) : ℝ :=
  let q := historyConcentrationConstant M (6*(H+1)) * (6*H+2) * (2:ℝ)^M.T
  max (sqrt (2*(1+2*q))) (sqrt (2*q)+8)

theorem sourceConstant_nonneg (M : Model d) (H : ℝ) : 0 ≤ sourceConstant M H :=
  (sqrt_nonneg _).trans (le_max_left _ _)

private theorem source_threshold_le {N q P B x : ℝ} (hN : 0 < N) (hq : 0 ≤ q)
    (hP : 0 ≤ P) (hB : 0 ≤ B) (hx : 0 ≤ x) :
    let v := (1+2*q)*P + q*B^2*x/N
    let κ := max (Real.sqrt (2*(1+2*q))) (Real.sqrt (2*q)+8)
    (Real.sqrt (2*(N*v)*x) + 8*B*x) / Real.sqrt N ≤
      κ * (Real.sqrt P * Real.sqrt x + B*x/Real.sqrt N) := by
  intro v κ
  let u := Real.sqrt (2*(1+2*q))*(Real.sqrt P*Real.sqrt x)*Real.sqrt N
  let w := Real.sqrt (2*q)*(B*x)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hv : 2*(N*v)*x = u^2+w^2 := by
    simp only [u,w,mul_pow,Real.sq_sqrt hP,Real.sq_sqrt hx,Real.sq_sqrt hN.le,
      Real.sq_sqrt (show 0 ≤ 2*q by positivity),Real.sq_sqrt (show 0 ≤ 2*(1+2*q) by positivity)]
    dsimp [v]; field_simp
  have hroot : Real.sqrt (2*(N*v)*x) ≤ u+w := Real.sqrt_le_iff.mpr ⟨add_nonneg hu hw, by
    rw [hv]; nlinarith [mul_nonneg hu hw]⟩
  have h₁ : u ≤ κ * (Real.sqrt P*Real.sqrt x) * Real.sqrt N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.sqrt_nonneg _)
  have h₂ : w + 8*B*x ≤ κ*(B*x) := by
    simpa only [w,κ,add_mul,mul_assoc] using mul_le_mul_of_nonneg_right
      (le_max_right (Real.sqrt (2*(1+2*q))) (Real.sqrt (2*q)+8)) (mul_nonneg hB hx)
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hN)).mpr
  calc
    _ ≤ κ*(Real.sqrt P*Real.sqrt x)*Real.sqrt N + κ*(B*x) := by linarith
    _ = _ := by field_simp

/-- The maximum over the completed batches has the two-sided maximal G3.13 tail. The
exceptional variance event is counted once for both signs. -/
theorem sourceMaximum_tail (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) {x : ℝ} (hx : 0 ≤ x) :
    (runLaw M n).real {ω | sourceConstant M H *
      (Real.sqrt (∫ z, f z^2 ∂M.prior) * Real.sqrt x + B*x / Real.sqrt (population (n+1))) <
      sourceMaximum S n H f ω} ≤ exp (-x)*3 := by
  let μ := runLaw M n
  let N := population (n+1)
  let J := ⌈N*H⌉₊
  let K := historyConcentrationConstant M (6*(H+1))
  let q := K * (6*H+2) * (2:ℝ)^M.T
  let P := ∫ z, f z^2 ∂M.prior
  let v := (1+2*q)*P + q*B^2*x/N
  let a := Real.sqrt (2*(N*v)*x)+8*B*x
  let b := sourceConstant M H * (Real.sqrt P * Real.sqrt x + B*x/Real.sqrt N)
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hP : 0 ≤ P := integral_nonneg fun _ => sq_nonneg _
  have hK : 0 < K := exp_pos _
  have hq : 0 < q := by dsimp only [q]; positivity
  have hB := (abs_nonneg _).trans (hb 0)
  rcases hx.eq_or_lt with rfl | hx
  · exact measureReal_le_one.trans (by norm_num)
  rcases hB.eq_or_lt with h0 | hB
  · subst B
    have hz : f = fun _ => 0 := funext fun z => abs_nonpos_iff.mp (hb z)
    subst f
    have : ∀ ω : Noise M n, sourceMaximum S n H (fun _ => 0) ω ≤ 0 :=
      fun ω => sourceMaximum_le S n (H := H) _ ω (fun j _ => by
        simp [sourceNumerator,innovation,prediction_zero])
    have he : {ω : Noise M n | sourceConstant M H * (Real.sqrt (∫ z, (0:ℝ)^2 ∂M.prior) *
        Real.sqrt x + 0*x/Real.sqrt (population (n+1))) < sourceMaximum S n H (fun _ => 0) ω} = ∅ := by
      ext ω; simp [(this ω).not_gt]
    rw [he,measureReal_empty]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hpos := sourceNumerator_freedman S n J hf hb hv hx
  have hneg := sourceNumerator_freedman S n J hf.neg (f := -f)
    (fun z => (abs_neg (f z)).le.trans (hb z)) hv hx
  simp only [sourceVarianceProxy_neg,sourceNumerator_neg] at hneg
  let posHit := {ω | sourceVarianceProxy S n J f ω ≤ v ∧ ∃ j ≤ J, a ≤ sourceNumerator S n f j ω}
  let negHit := {ω | sourceVarianceProxy S n J f ω ≤ v ∧ ∃ j ≤ J, a ≤ -sourceNumerator S n f j ω}
  let V := {ω | v < sourceVarianceProxy S n J f ω}
  change μ.real posHit ≤ _ at hpos
  change μ.real negHit ≤ _ at hneg
  have hvar : μ.real V ≤ exp (-x) := by
    have h := sourceVarianceProxy_exponential_tail S hInv n J hH le_rfl hf hb x
    dsimp only [V,v,q,K,P,μ,N]
    convert h using 3 with ω
    ring_nf
  have hba : a / Real.sqrt N ≤ b := source_threshold_le hN hq.le hP hB.le hx.le
  have hsub : {ω | b < sourceMaximum S n H f ω} ⊆ (posHit ∪ negHit) ∪ V := by
    intro ω hω
    by_cases hvω : v < sourceVarianceProxy S n J f ω
    · exact Or.inr hvω
    apply Or.inl
    by_contra h
    apply (not_lt_of_ge (sourceMaximum_le S n (H := H) f ω ?_)) hω
    intro j hj
    have h₁ : ¬a ≤ sourceNumerator S n f j ω := fun he => h (Or.inl ⟨le_of_not_gt hvω,j,hj,he⟩)
    have h₂ : ¬a ≤ -sourceNumerator S n f j ω := fun he => h (Or.inr ⟨le_of_not_gt hvω,j,hj,he⟩)
    exact (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [lt_of_not_ge h₂],le_of_not_ge h₁⟩)
      (Real.sqrt_nonneg _)).trans hba
  apply (measureReal_mono (μ := μ) hsub).trans
  calc
    μ.real ((posHit ∪ negHit) ∪ V) ≤ μ.real (posHit ∪ negHit) + μ.real V := measureReal_union_le _ _
    _ ≤ (μ.real posHit + μ.real negHit) + μ.real V := add_le_add_left (measureReal_union_le posHit negHit) _
    _ ≤ exp (-x)*3 := by linarith

end ParticleReview.Batch
