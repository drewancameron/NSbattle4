module

public import SourceBernstein
public import HistoricalConcentration
public import BirthSourceMoments

/-! # Maximal Bernstein concentration of the physical source (G3.13) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real

namespace NestedSampling
variable {d : ℕ}

/-- Sum of the original centred iid payoffs and the first `k` completed birth
innovations, before division by the square root of the population. -/
def sourceNumerator (D : SamplerData d) (n : ℕ) (f : Point d → ℝ) (k : ℕ)
    (ω : Noise D n) : ℝ :=
  (∑ i : Label n, (f (ω.1 i) - ∫ x, f x ∂D.prior)) + birthNoiseSum D n f k ω

/-- The normalized source in G3.4, including the fractional last birth. -/
def interpolatedSource (D : SamplerData d) (n : ℕ) (f : Point d → ℝ)
    (ω : Noise D n) (t : ℝ) : ℝ :=
  Real.sqrt (population n) * (liveMean D n ω 0 f - ∫ x, f x ∂D.prior) +
    Real.sqrt (population n) * birthNoiseAt D n f t ω

private theorem survivorBirthMean_neg (D : SamplerData d) {n : ℕ} (X : Label n → Point d)
    (o : OrderCode n) (f : Point d → ℝ) :
    survivorBirthMean D X o (-f) = -survivorBirthMean D X o f := by
  simp [survivorBirthMean,walkTest,integral_neg,Finset.sum_neg_distrib,neg_div]

private theorem sourceNumerator_neg (D : SamplerData d) (n : ℕ) (f : Point d → ℝ)
    (k : ℕ) (ω : Noise D n) : sourceNumerator D n (-f) k ω = -sourceNumerator D n f k ω := by
  simp only [sourceNumerator,Pi.neg_apply,integral_neg,birthNoiseSum,birthInnovation,survivorBirthMean_neg]
  simp only [show ∀ a b : ℝ, -a - -b = -(a-b) by intros; ring,Finset.sum_neg_distrib,neg_add]

private theorem sourceVarianceProxy_neg (M : Model d) (n J : ℕ) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) : sourceVarianceProxy M n J (-f) ω = sourceVarianceProxy M n J f ω := by
  simp [sourceVarianceProxy,variance_neg,birthPredictableCov,survivorBirthMean_neg]

private theorem sourceVarianceProxy_mono_ae (M : Model d) (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, Monotone (fun k => sourceVarianceProxy M n k f ω) := by
  let D := M.toSamplerData
  let μ := runLaw D n
  have hcov (j) : ∀ᵐ ω ∂μ, 0 ≤ birthPredictableCov D n j f f ω := by
    have he := condExp_birthInnovation_mul D n j f f hf hf ⟨B,hb⟩ ⟨B,hb⟩
    have hn := condExp_nonneg (m := deletionSigma D n j)
      (ae_of_all μ fun ω => mul_self_nonneg (birthInnovation D n j f ω))
    filter_upwards [he,hn] with ω h h' using h ▸ h'
  filter_upwards [ae_all_iff.mpr hcov] with ω hω
  apply monotone_nat_of_le_succ
  intro k
  simp only [sourceVarianceProxy,Finset.sum_range_succ]
  gcongr
  · unfold population; positivity
  · exact le_add_of_nonneg_right (hω k)

private theorem sourceBernsteinProcess_eq (M : Model d) (n : ℕ) (f : Point d → ℝ)
    (θ B : ℝ) (k : ℕ) (ω : Noise M.toSamplerData n) :
    sourceBernsteinProcess M.toSamplerData n f θ B k ω = exp (θ * sourceNumerator M.toSamplerData n f k ω -
      bernsteinCoeff θ B * (population n * sourceVarianceProxy M n k f ω)) := by
  have hN : 0 < population n := by unfold population; positivity
  unfold sourceBernsteinProcess sourceVarianceProxy sourceNumerator birthNoiseSum
  congr 1
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum, Finset.sum_const,Finset.card_univ,
    Label,Fintype.card_fin,nsmul_eq_mul]
  dsimp only [population] at *
  push_cast
  field_simp
  ring

/-- Bernstein optimization in unscaled units, retaining the full variance term and
the linear term from the bounded increments. -/
private theorem bernstein_tilt {v b x : ℝ} (hv : 0 < v) (hb : 0 ≤ b) (hx : 0 < x) :
    let a := Real.sqrt (2*v*x)+2*b*x
    ∃ θ : ℝ, 0 ≤ θ ∧ θ*b < 1 ∧ x ≤ θ*a - θ^2/(2*(1-θ*b))*v := by
  intro a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hden : 0 < v+b*a := by positivity
  refine ⟨a/(v+b*a), div_nonneg ha hden.le, ?_, ?_⟩
  · rw [div_mul_eq_mul_div,div_lt_one hden]; linarith
  · have hid : 1 - a/(v+b*a)*b = v/(v+b*a) := by field_simp; ring
    rw [hid]
    have heq : a/(v+b*a)*a - (a/(v+b*a))^2/(2*(v/(v+b*a)))*v = a^2/(2*(v+b*a)) := by
      field_simp; ring
    rw [heq,le_div_iff₀ (by positivity)]
    have hsq := Real.sq_sqrt (show 0 ≤ 2*v*x by positivity)
    dsimp [a]
    nlinarith [mul_nonneg (mul_nonneg hb hx.le) (Real.sqrt_nonneg (2*v*x))]

/-- One-sided maximal Freedman bound for the unscaled initial-plus-birth sum;
the variance budget is expressed in the normalized units of G3.12. -/
theorem sourceNumerator_freedman (M : Model d) (n J : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    (runLaw M.toSamplerData n).real {ω | sourceVarianceProxy M n J f ω ≤ v ∧
      ∃ j ≤ J, Real.sqrt (2*(population n*v)*x)+4*B*x ≤ sourceNumerator M.toSamplerData n f j ω} ≤
    exp (-x) := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let N := population n
  let a := Real.sqrt (2*(N*v)*x)+4*B*x
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  obtain ⟨θ,hθ,hs,ha⟩ := bernstein_tilt (v := N*v) (b := 2*B) (mul_pos hN hv) (by positivity) hx
  change x ≤ θ*(Real.sqrt (2*(N*v)*x)+2*(2*B)*x) - bernsteinCoeff θ B * (N*v) at ha
  rw [show 2*(2*B)=4*B by ring] at ha
  have hc : 0 ≤ bernsteinCoeff θ B := div_nonneg (sq_nonneg _) (by linarith)
  let hit := {ω | ∃ j ≤ J, exp x ≤ sourceBernsteinProcess D n f θ B j ω}
  have hsub : ∀ᵐ ω ∂μ, (sourceVarianceProxy M n J f ω ≤ v ∧ ∃ j ≤ J, a ≤ sourceNumerator D n f j ω) → ω ∈ hit := by
    filter_upwards [sourceVarianceProxy_mono_ae M n hf hb] with ω hmono
    rintro ⟨hvar,k,hk,hcross⟩
    refine ⟨k,hk,?_⟩
    rw [sourceBernsteinProcess_eq]
    apply exp_le_exp.mpr
    exact ha.trans (sub_le_sub (mul_le_mul_of_nonneg_left hcross hθ)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hmono hk).trans hvar) hN.le) hc))
  have htail := sourceBernsteinProcess_crossing D n hf hb hθ hs J (exp_pos x).le
  apply (ENNReal.toReal_mono (measure_ne_top μ hit) (measure_mono_ae hsub)).trans
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos x),mul_comm]
  exact htail

/-- On the physical horizon the source is a convex interpolation of finitely many knots. -/
theorem interpolatedSource_knots (D : SamplerData d) (n : ℕ) (f : Point d → ℝ) (H : ℝ) :
    let J := ⌈population n * H⌉₊
    ∃ (i j : ClockInterval H → Fin (J+1)) (a : ClockInterval H → ℝ),
    (∀ t, a t ∈ Icc (0:ℝ) 1) ∧ ∀ ω (t : ClockInterval H), interpolatedSource D n f ω t =
      (1-a t) * (sourceNumerator D n f (i t) ω / Real.sqrt (population n)) +
      a t * (sourceNumerator D n f (j t) ω / Real.sqrt (population n)) := by
  intro J
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  let i (t : ClockInterval H) : Fin (J+1) := ⟨completed n t,Nat.lt_succ_of_le
    ((Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left t.2.2 hN.le)))⟩
  let j (t : ClockInterval H) : Fin (J+1) := ⟨⌈N*(t:ℝ)⌉₊,Nat.lt_succ_of_le
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left t.2.2 hN.le))⟩
  let a (t : ClockInterval H) := N*(t:ℝ) - completed n t
  refine ⟨i,j,a,fun t => ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le t.2.1)),
    (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le⟩,?_⟩
  intro ω t
  let m := ∫ x, f x ∂D.prior
  let S := birthNoiseSum D n f
  let I := ∑ k : Label n, (f (ω.1 k) - m)
  have hb' := Real.sqrt_pos.mpr hN
  have hsq := Real.sq_sqrt hN.le
  have scale (x : ℝ) : Real.sqrt N * (x/N) = x / Real.sqrt N := by
    field_simp; nlinarith only [congrArg (x * ·) hsq]
  have hinit : liveMean D n ω 0 f - m = I/N := by
    change (∑ i : Label n, f (ω.1 i)) / N - m = (∑ i : Label n, (f (ω.1 i)-m))/N
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [N,population]; push_cast; field_simp
  change Real.sqrt N * (liveMean D n ω 0 f - m) + Real.sqrt N * ((S (completed n t) ω +
    a t * birthInnovation D n (completed n t) f ω)/N) = (1-a t)*((I+S (completed n t) ω)/Real.sqrt N) +
      a t *((I + S ⌈N*(t:ℝ)⌉₊ ω)/Real.sqrt N)
  rw [hinit,scale,scale]
  by_cases he : ⌈N*(t:ℝ)⌉₊ = completed n t
  · have hi := Nat.le_ceil (N*(t:ℝ))
    rw [he] at hi
    have h0 : a t = 0 := sub_eq_zero.mpr (hi.antisymm (Nat.floor_le (mul_nonneg hN.le t.2.1)))
    simp [h0,add_div]
  · have hc : ⌈N*(t:ℝ)⌉₊ = completed n t + 1 := by
      have h₁ := Nat.floor_le_ceil (N*(t:ℝ))
      have h₂ := Nat.ceil_le_floor_add_one (N*(t:ℝ))
      change ⌈N*(t:ℝ)⌉₊ ≠ ⌊N*(t:ℝ)⌋₊ at he
      change ⌈N*(t:ℝ)⌉₊ = ⌊N*(t:ℝ)⌋₊ + 1
      omega
    rw [hc]
    simp only [S,birthNoiseSum,Finset.sum_range_succ]
    ring

/-- Borel measurability of the exact source supremum, including its fractional last cell. -/
theorem measurable_interpolatedSource_sup (D : SamplerData d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) :
    Measurable (supError H (interpolatedSource D n f)) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨i,j,a,ha,he⟩ := interpolatedSource_knots D n f H
  have hS := martingale_birthNoiseSum D n f hf ⟨B,hb⟩
  have hm (k : ℕ) : Measurable (sourceNumerator D n f k) :=
    (Finset.measurable_fun_sum Finset.univ fun i _ => ((hf.comp ((measurable_pi_apply i).comp measurable_fst)).sub_const _)).add
      ((hS.stronglyAdapted k).measurable.mono ((completedFiltration D n).le _) le_rfl)
  have hgrid : Measurable (fun ω (k : Fin (⌈population n*H⌉₊+1)) => sourceNumerator D n f k ω / Real.sqrt (population n)) :=
    Measurable.of_eval fun k => (hm k).div_const _
  change Measurable (fun ω => ⨆ t : ClockInterval H, |interpolatedSource D n f ω t|)
  simp_rw [he]
  exact (measurable_grid_sup i j a ha).comp hgrid

/-- A bound at the completed knots through the ceiling event controls the full polygon. -/
theorem source_sup_le_of_knots (D : SamplerData d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (f : Point d → ℝ) (ω : Noise D n) {b : ℝ}
    (hb : ∀ j ≤ ⌈population n*H⌉₊, |sourceNumerator D n f j ω| / Real.sqrt (population n) ≤ b) :
    supError H (interpolatedSource D n f) ω ≤ b := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨i,j,a,ha,he⟩ := interpolatedSource_knots D n f H
  apply ciSup_le
  intro t
  change |interpolatedSource D n f ω t| ≤ _
  rw [he]
  apply abs_convex_grid_le (ha t)
  all_goals rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]; exact hb _ (Nat.le_of_lt_succ (Fin.isLt _))

/-- A deterministic finite-row envelope for the source supremum. Its size may grow with `n`. -/
theorem bounded_interpolatedSource_sup (D : SamplerData d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (_hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) :
    ∃ C : ℝ, ∀ ω, |supError H (interpolatedSource D n f) ω| ≤ C := by
  let J := ⌈population n*H⌉₊
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let C := ((population n + J) * (2*B))/Real.sqrt (population n)
  have hB := (abs_nonneg _).trans (hb 0)
  have hπ : |∫ z, f z ∂D.prior| ≤ B := by
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (f := f) (ae_of_all D.prior hb)
  have hn (ω : Noise D n) (k : ℕ) (hk : k ≤ J) : |sourceNumerator D n f k ω| / Real.sqrt (population n) ≤ C := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    refine (abs_add_le _ _).trans ?_
    have hi := (Finset.abs_sum_le_sum_abs (fun i : Label n => f (ω.1 i) - ∫ z, f z ∂D.prior) Finset.univ).trans
      (Finset.sum_le_sum (fun (i : Label n) _ => (abs_sub _ _).trans (add_le_add (hb (ω.1 i)) hπ)))
    have hs := (Finset.abs_sum_le_sum_abs (fun j => birthInnovation D n j f ω) (Finset.range k)).trans
      (Finset.sum_le_sum (fun j _ => abs_birthInnovation_le D n j f hb ω))
    simp only [Finset.sum_const,Finset.card_univ,Label,Fintype.card_fin,Finset.card_range,nsmul_eq_mul] at hi hs
    change _ + |∑ j ∈ Finset.range k, birthInnovation D n j f ω| ≤ _
    apply (add_le_add hi hs).trans
    have ht := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k:ℝ) ≤ J) (by positivity : 0 ≤ 2*B)
    simp only [population,Nat.cast_add,Nat.cast_ofNat]
    linarith
  refine ⟨C,fun ω => ?_⟩
  have hu := source_sup_le_of_knots D n hH f ω (hn ω)
  have hpoint (t : ClockInterval H) : |interpolatedSource D n f ω t| ≤ C := by
    obtain ⟨i,j,a,ha,he⟩ := interpolatedSource_knots D n f H
    rw [he]
    apply abs_convex_grid_le (ha t)
    all_goals rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]; exact hn _ _ (Nat.le_of_lt_succ (Fin.isLt _))
  have h0 := le_ciSup (f := fun t : ClockInterval H => |interpolatedSource D n f ω t|)
    ⟨C,forall_mem_range.mpr hpoint⟩ (⟨0,le_rfl,hH⟩ : ClockInterval H)
  have hnonneg : 0 ≤ supError H (interpolatedSource D n f) ω := (abs_nonneg _).trans h0
  rw [abs_of_nonneg hnonneg]
  exact hu

/-- The manuscript's horizon constant κ in G3.13 with `v₀=1+2KDc` and `v₁=KDc`. -/
def sourceConcentrationConstant (M : Model d) (H : ℝ) : ℝ :=
  let q := historyConcentrationConstant M H * (2*H+1) * (2:ℝ)^M.T
  max (Real.sqrt (2*(1+2*q))) (Real.sqrt (2*q)+4)

theorem sourceConcentrationConstant_nonneg (M : Model d) {H : ℝ} (_hH : 0 ≤ H) :
    0 ≤ sourceConcentrationConstant M H := (Real.sqrt_nonneg _).trans (le_max_left _ _)

private theorem source_threshold_le {N q P B x : ℝ} (hN : 0 < N) (hq : 0 ≤ q)
    (hP : 0 ≤ P) (hB : 0 ≤ B) (hx : 0 ≤ x) :
    let v := (1+2*q)*P + q*B^2*x/N
    let κ := max (Real.sqrt (2*(1+2*q))) (Real.sqrt (2*q)+4)
    (Real.sqrt (2*(N*v)*x) + 4*B*x) / Real.sqrt N ≤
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
  have h₂ : w + 4*B*x ≤ κ*(B*x) := by
    simpa only [w,κ,add_mul,mul_assoc] using mul_le_mul_of_nonneg_right
      (le_max_right (Real.sqrt (2*(1+2*q))) (Real.sqrt (2*q)+4)) (mul_nonneg hB hx)
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hN)).mpr
  calc
    _ ≤ κ*(Real.sqrt P*Real.sqrt x)*Real.sqrt N + κ*(B*x) := by linarith
    _ = _ := by field_simp

/-- The original interpolated source has the two-sided maximal G3.13 tail. The
exceptional variance event is counted once for both signs. -/
theorem interpolatedSource_tail (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) {x : ℝ} (hx : 0 ≤ x) :
    (runLaw M.toSamplerData n).real {ω | sourceConcentrationConstant M H *
      (Real.sqrt (∫ z, f z^2 ∂M.prior) * Real.sqrt x + B*x / Real.sqrt (population n)) <
      supError H (interpolatedSource M.toSamplerData n f) ω} ≤ exp (-x)*3 := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let N := population n
  let J := ⌈N*H⌉₊
  let K := historyConcentrationConstant M H
  let q := K * (2*H+1) * (2:ℝ)^M.T
  let P := ∫ z, f z^2 ∂M.prior
  let v := (1+2*q)*P + q*B^2*x/N
  let a := Real.sqrt (2*(N*v)*x)+4*B*x
  let b := sourceConcentrationConstant M H * (Real.sqrt P * Real.sqrt x + B*x/Real.sqrt N)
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
    have : ∀ ω : Noise D n, supError H (interpolatedSource D n (fun _ => 0)) ω ≤ 0 :=
      fun ω => source_sup_le_of_knots D n hH _ ω (fun j _ => by
        simp [sourceNumerator,birthNoiseSum,birthInnovation,survivorBirthMean,walkTest])
    have he : {ω : Noise D n | sourceConcentrationConstant M H * (Real.sqrt (∫ z, (0:ℝ)^2 ∂M.prior) *
        Real.sqrt x + 0*x/Real.sqrt (population n)) < supError H (interpolatedSource D n (fun _ => 0)) ω} = ∅ := by
      ext ω; simp [(this ω).not_gt]
    rw [he,measureReal_empty]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hpos := sourceNumerator_freedman M n J hf hb hv hx
  have hneg := sourceNumerator_freedman M n J hf.neg (f := -f)
    (fun z => (abs_neg (f z)).le.trans (hb z)) hv hx
  simp only [sourceVarianceProxy_neg,sourceNumerator_neg] at hneg
  let posHit := {ω | sourceVarianceProxy M n J f ω ≤ v ∧ ∃ j ≤ J, a ≤ sourceNumerator D n f j ω}
  let negHit := {ω | sourceVarianceProxy M n J f ω ≤ v ∧ ∃ j ≤ J, a ≤ -sourceNumerator D n f j ω}
  let V := {ω | v < sourceVarianceProxy M n J f ω}
  change μ.real posHit ≤ _ at hpos
  change μ.real negHit ≤ _ at hneg
  have hvar : μ.real V ≤ exp (-x) := by
    have h := sourceVarianceProxy_exponential_tail M n J hH le_rfl hf hb x
    dsimp only [V,v,q,K,P,μ,D,N]
    convert h using 3 with ω
    ring_nf
  have hba : a / Real.sqrt N ≤ b := source_threshold_le hN hq.le hP hB.le hx.le
  have hsub : {ω | b < supError H (interpolatedSource D n f) ω} ⊆ (posHit ∪ negHit) ∪ V := by
    intro ω hω
    by_cases hvω : v < sourceVarianceProxy M n J f ω
    · exact Or.inr hvω
    apply Or.inl
    by_contra h
    apply (not_lt_of_ge (source_sup_le_of_knots D n hH f ω ?_)) hω
    intro j hj
    have h₁ : ¬a ≤ sourceNumerator D n f j ω := fun he => h (Or.inl ⟨le_of_not_gt hvω,j,hj,he⟩)
    have h₂ : ¬a ≤ -sourceNumerator D n f j ω := fun he => h (Or.inr ⟨le_of_not_gt hvω,j,hj,he⟩)
    exact (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [lt_of_not_ge h₂],le_of_not_ge h₁⟩)
      (Real.sqrt_nonneg _)).trans hba
  apply (measureReal_mono (μ := μ) hsub).trans
  calc
    μ.real ((posHit ∪ negHit) ∪ V) ≤ μ.real (posHit ∪ negHit) + μ.real V := measureReal_union_le _ _
    _ ≤ (μ.real posHit + μ.real negHit) + μ.real V := add_le_add_left (measureReal_union_le posHit negHit) _
    _ ≤ exp (-x)*3 := by linarith

end NestedSampling
