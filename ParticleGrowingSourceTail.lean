module

public import ParticleGrowingVariance
public import ParticleGrowingFreedman
import all RefreshSourceConcentration
public import SourceConcentration

/-! # The G3.13 two-sided source tail for growing batches through a fixed batch index -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Keep initialization and every completed batch through the ceiling, with
the same root-population normalization at each index. -/
def sourceMaximum (k : Width n) (H : ℝ) (f : Point d → ℝ) (ω : Noise M k) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (⌈H / fraction k⌉₊+1) =>
    |sourceNumerator S k f j.val ω| / sqrt (population n))

theorem sourceMaximum_nonneg (k : Width n) (H : ℝ) (f : Point d → ℝ) (ω : Noise M k) :
    0 ≤ sourceMaximum S k H f ω :=
  Finset.le_sup'_of_le _ (Finset.mem_univ 0) (div_nonneg (abs_nonneg _) (sqrt_nonneg _))

theorem measurable_sourceMaximum (k : Width n) (H : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (_hb : ∀ z, |f z| ≤ B) :
    Measurable (sourceMaximum S k H f) := by
  let g (j : Fin (⌈H / fraction k⌉₊+1)) (ω : Noise M k) :=
    |sourceNumerator S k f j.val ω| / sqrt (population n)
  have hm (j) : Measurable (g j) := by
    simpa only [g, ← Real.norm_eq_abs] using
      (measurable_sourceNumerator S k hf j.val).norm.div_const (sqrt (population n))
  convert Finset.measurable_sup' Finset.univ_nonempty (fun j _ => hm j) using 1
  ext ω
  exact (Finset.sup'_apply Finset.univ_nonempty g ω).symm

theorem sourceNumerator_le_sourceMaximum (k : Width n) {H : ℝ} (f : Point d → ℝ)
    (ω : Noise M k) {j : ℕ} (hj : j ≤ ⌈H / fraction k⌉₊) :
    |sourceNumerator S k f j ω| / sqrt (population n) ≤ sourceMaximum S k H f ω :=
  Finset.le_sup'_of_le _ (Finset.mem_univ ⟨j,Nat.lt_succ_of_le hj⟩) le_rfl

theorem sourceMaximum_le (k : Width n) {H : ℝ} (f : Point d → ℝ) (ω : Noise M k) {b : ℝ}
    (hb : ∀ j ≤ ⌈H / fraction k⌉₊, |sourceNumerator S k f j ω| / sqrt (population n) ≤ b) :
    sourceMaximum S k H f ω ≤ b :=
  Finset.sup'_le _ _ fun j _ => hb _ (Nat.le_of_lt_succ j.isLt)

def sourceConstant (M : Model d) (H : ℝ) : ℝ :=
  let q := historyConcentrationConstant M H * (2*H+1) * (2:ℝ)^M.T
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
    (k : Width n) (hk : fraction k ≤ 1/2) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) {x : ℝ} (hx : 0 ≤ x) :
    (runLaw M k).real {ω | sourceConstant M H *
      (Real.sqrt (∫ z, f z^2 ∂M.prior) * Real.sqrt x + B*x / Real.sqrt (population n)) <
      sourceMaximum S k H f ω} ≤ exp (-x)*3 := by
  let μ := runLaw M k
  let N := population n
  let J := ⌈H / fraction k⌉₊
  let K := historyConcentrationConstant M H
  let q := K * (2*H+1) * (2:ℝ)^M.T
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
    have : ∀ ω : Noise M k, sourceMaximum S k H (fun _ => 0) ω ≤ 0 :=
      fun ω => sourceMaximum_le S k (H := H) _ ω (fun j _ => by
        simp [sourceNumerator,innovation,prediction_zero])
    have he : {ω : Noise M k | sourceConstant M H * (Real.sqrt (∫ z, (0:ℝ)^2 ∂M.prior) *
        Real.sqrt x + 0*x/Real.sqrt (population n)) < sourceMaximum S k H (fun _ => 0) ω} = ∅ := by
      ext ω; simp [(this ω).not_gt]
    rw [he,measureReal_empty]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hpos := sourceNumerator_freedman S k J hf hb hv hx
  have hneg := sourceNumerator_freedman S k J hf.neg (f := -f)
    (fun z => (abs_neg (f z)).le.trans (hb z)) hv hx
  simp only [sourceVarianceProxy_neg,sourceNumerator_neg] at hneg
  let posHit := {ω | sourceVarianceProxy S k J f ω ≤ v ∧ ∃ j ≤ J, a ≤ sourceNumerator S k f j ω}
  let negHit := {ω | sourceVarianceProxy S k J f ω ≤ v ∧ ∃ j ≤ J, a ≤ -sourceNumerator S k f j ω}
  let V := {ω | v < sourceVarianceProxy S k J f ω}
  change μ.real posHit ≤ _ at hpos
  change μ.real negHit ≤ _ at hneg
  have hvar : μ.real V ≤ exp (-x) := by
    have h := sourceVarianceProxy_exponential_tail S hInv k hk J hH le_rfl hf hb x
    dsimp only [V,v,q,K,P,μ,N]
    convert h using 3 with ω
    ring_nf
  have hba : a / Real.sqrt N ≤ b := source_threshold_le hN hq.le hP hB.le hx.le
  have hsub : {ω | b < sourceMaximum S k H f ω} ⊆ (posHit ∪ negHit) ∪ V := by
    intro ω hω
    by_cases hvω : v < sourceVarianceProxy S k J f ω
    · exact Or.inr hvω
    apply Or.inl
    by_contra h
    apply (not_lt_of_ge (sourceMaximum_le S k (H := H) f ω ?_)) hω
    intro j hj
    have h₁ : ¬a ≤ sourceNumerator S k f j ω := fun he => h (Or.inl ⟨le_of_not_gt hvω,j,hj,he⟩)
    have h₂ : ¬a ≤ -sourceNumerator S k f j ω := fun he => h (Or.inr ⟨le_of_not_gt hvω,j,hj,he⟩)
    exact (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [lt_of_not_ge h₂],le_of_not_ge h₁⟩)
      (Real.sqrt_nonneg _)).trans hba
  apply (measureReal_mono (μ := μ) hsub).trans
  calc
    μ.real ((posHit ∪ negHit) ∪ V) ≤ μ.real (posHit ∪ negHit) + μ.real V := measureReal_union_le _ _
    _ ≤ (μ.real posHit + μ.real negHit) + μ.real V := add_le_add_left (measureReal_union_le posHit negHit) _
    _ ≤ exp (-x)*3 := by linarith

end ParticleReview.Growing
