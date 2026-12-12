module

public import BirthPredictionMass
public import BirthNoiseLimit
public import BirthBracket
public import InitialCovariance
import StoppingMeasurability
import Mathlib.MeasureTheory.Function.LpOrder

/-! # Second moments of the physical birth martingale (G2T.46, G3.15) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace NestedSampling
variable {d : ℕ}

/-- The terminal second moment of the innovation sum is bounded by the row-averaged
sum of the deletion-history predictions of the squared test. -/
theorem integral_birthNoiseSum_sq_le_predictions (D : SamplerData d) (n J : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ ω, (birthNoiseSum D n f J ω)^2 ∂runLaw D n) ≤
      ∫ ω, ∑ k ∈ Finset.range J, survivorBirthMean D (live D n ω k) (ω.2 k).1
        (fun x => f x ^ 2) ∂runLaw D n := by
  let μ := runLaw D n
  have hs : (fun x => f x ^ 2) = f * f := by ext x; simp [sq]
  rw [hs]
  simp only [birthNoiseSum, sq]
  rw [integral_birthInnovation_sum_mul D n _ (fun _ => f) (fun _ => f)
    (fun _ => hf) (fun _ => hf) (fun _ => ⟨B,hb⟩) (fun _ => ⟨B,hb⟩)]
  have hc (k) : Integrable (birthPredictableCov D n k f f) μ :=
    integrable_condExp.congr (condExp_birthInnovation_mul D n k f f hf hf ⟨B,hb⟩ ⟨B,hb⟩)
  have hp (k) := (borelBirthLaw D n k (f*f) (hf.mul hf) ⟨B*B, fun x => by
    rw [Pi.mul_apply,abs_mul]; exact mul_self_le_mul_self (abs_nonneg _) (hb x)⟩).2.2.1
  apply integral_mono (integrable_finsetSum _ fun k _ => hc k) (integrable_finsetSum _ fun k _ => hp k)
  intro ω
  apply Finset.sum_le_sum
  intro k _
  exact sub_le_self _ (mul_self_nonneg _)

/-- For a deterministic bounded Borel test the prior square controls the completed
innovation variance uniformly in the row and in event counts through the horizon. -/
theorem integral_scaled_birthNoiseSum_sq_le (M : Model d) (n J : ℕ) {H : ℝ}
    (hH : 0 ≤ H) (hJ : J ≤ ⌈population n * H⌉₊) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ ω, (birthNoiseSum M.toSamplerData n f J ω / Real.sqrt (population n))^2
      ∂runLaw M.toSamplerData n) ≤
      (Real.exp ((2 : ℝ)^M.T * (2*H+1)) - 1) * ∫ x, f x ^ 2 ∂M.prior := by
  have hN : 0 < population n := by unfold population; positivity
  simp_rw [div_pow, Real.sq_sqrt hN.le]
  rw [integral_div]
  have h := integral_sum_survivorBirthMean_le_horizon M n J hH hJ (hf.pow_const 2)
    (fun x => sq_nonneg (f x)) (B := B*B) (fun x => by
      rw [abs_of_nonneg (sq_nonneg _),sq, ← abs_mul_self (f x),abs_mul]
      exact mul_self_le_mul_self (abs_nonneg _) (hb x))
  rw [integral_div] at h
  exact (div_le_div_of_nonneg_right (integral_birthNoiseSum_sq_le_predictions _ n J hf hb) hN.le).trans h


/-- Maximum absolute innovation sum after any of the first `J` completed events,
including the initial empty sum. -/
def birthNoiseMax (D : SamplerData d) (n : ℕ) (f : Point d → ℝ) : ℕ → Noise D n → ℝ
  | 0 => fun _ => 0
  | k+1 => fun ω => max (birthNoiseMax D n f k ω) |birthNoiseSum D n f (k+1) ω|

private theorem birthNoiseMax_nonneg (D : SamplerData d) (n : ℕ) (f : Point d → ℝ)
    (k : ℕ) (ω : Noise D n) : 0 ≤ birthNoiseMax D n f k ω := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact (abs_nonneg _).trans (le_max_right _ _)

private theorem integral_weight_mul_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} {F : Filtration ℕ ‹MeasurableSpace Ω›}
    (hS : Martingale S F μ) {k J : ℕ} (hk : k ≤ J) {w : Ω → ℝ} (hw : Measurable[F k] w)
    (hn : 0 ≤ w) {C : ℝ} (hb : ∀ ω, |w ω| ≤ C) :
    (∫ ω, w ω * |S k ω| ∂μ) ≤ ∫ ω, w ω * |S J ω| ∂μ := by
  let X := fun ω => |S J ω|
  have hX : Integrable X μ := (hS.integrable J).abs
  have hm : AEStronglyMeasurable w μ := (hw.mono (F.le k) le_rfl).aestronglyMeasurable
  have hb' := ae_of_all μ hb
  have hi := hX.bdd_mul hm hb'
  have he := condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable hi hX
  calc
    _ ≤ ∫ ω, w ω * μ[X | F k] ω ∂μ := by
      apply integral_mono_ae ((hS.integrable k).abs.bdd_mul hm hb') (integrable_condExp.bdd_mul hm hb')
      filter_upwards [hS.condExp_ae_eq hk, norm_condExp_le (m := F k) (μ := μ) (S J)] with ω h₁ h₂
      apply mul_le_mul_of_nonneg_left _ (hn ω)
      simpa only [← h₁,Real.norm_eq_abs] using h₂
    _ = ∫ ω, w ω * |S J ω| ∂μ := (integral_congr_ae he.symm).trans (integral_condExp (F.le k))

/-- Finite-row Doob L² inequality, through the `J`th completed replacement. -/
theorem integral_birthNoiseMax_sq_le_terminal (D : SamplerData d) (n J : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ ω, (birthNoiseMax D n f J ω)^2 ∂runLaw D n) ≤
      4 * ∫ ω, (birthNoiseSum D n f J ω)^2 ∂runLaw D n := by
  let U := birthNoiseMax D n f
  let S := birthNoiseSum D n f
  let F := completedFiltration D n
  let μ := runLaw D n
  have hS : Martingale S F μ := martingale_birthNoiseSum D n f hf ⟨B,hb⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hsB (k : ℕ) (ω : Noise D n) : |S k ω| ≤ k*(2*B) := by
    calc
      _ ≤ ∑ j ∈ Finset.range k, |birthInnovation D n j f ω| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _j ∈ Finset.range k, 2*B := Finset.sum_le_sum fun j _ => abs_birthInnovation_le D n j f hb ω
      _ = _ := by simp
  have huB (k : ℕ) (ω : Noise D n) : U k ω ≤ k*(2*B) := by
    induction k with
    | zero => simp [U,birthNoiseMax]
    | succ k ih =>
      refine max_le (ih.trans ?_) (hsB _ _)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (by positivity)
  have huN (k : ℕ) (ω : Noise D n) : 0 ≤ U k ω := birthNoiseMax_nonneg ..
  have huM (k : ℕ) : Measurable[F k] (U k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      exact (ih.mono (F.mono (Nat.le_succ k)) le_rfl).max (continuous_abs.measurable.comp (hS.stronglyAdapted (k+1)).measurable)
  have huI (k : ℕ) : MemLp (U k) 2 μ := .of_bound
    ((huM k).mono (F.le k) le_rfl).aestronglyMeasurable (k*(2*B))
    (ae_of_all _ fun ω => (abs_of_nonneg (huN k ω)).trans_le (huB k ω))
  have hsI (k : ℕ) : MemLp (S k) 2 μ := .of_bound (hS.integrable k).aestronglyMeasurable _
    (ae_of_all _ (hsB k))
  let X := fun ω => |S J ω|
  have hxI : MemLp X 2 μ := by simpa only [X,← Real.norm_eq_abs] using (hsI J).norm
  have hprod (k : ℕ) : Integrable (fun ω => U k ω * X ω) μ := (huI k).integrable_mul hxI
  have hpartial (k : ℕ) (hk : k ≤ J) : (∫ ω, (U k ω)^2 ∂μ) ≤ 2 * ∫ ω, U k ω * X ω ∂μ := by
    induction k with
    | zero => simp [U,birthNoiseMax]
    | succ k ih =>
      let w := fun ω => U (k+1) ω - U k ω
      have hwN (ω) : 0 ≤ w ω := sub_nonneg.mpr (le_max_left _ _)
      have hwM : Measurable[F (k+1)] w := (huM _).sub ((huM k).mono (F.mono (Nat.le_succ k)) le_rfl)
      have hwB (ω) : |w ω| ≤ (k+1 : ℕ)*(2*B) := by
        rw [abs_of_nonneg (hwN ω)]
        exact (sub_le_self _ (huN k ω)).trans (huB _ ω)
      have hweight := integral_weight_mul_abs_le hS hk hwM hwN hwB
      have hdiff : (∫ ω, (U (k+1) ω)^2 ∂μ) - (∫ ω, (U k ω)^2 ∂μ) ≤
          2 * ∫ ω, w ω * |S (k+1) ω| ∂μ := by
        rw [← integral_sub (huI _).integrable_sq (huI _).integrable_sq, ← integral_const_mul]
        apply integral_mono ((huI _).integrable_sq.sub (huI _).integrable_sq)
          ((((hS.integrable _).abs.bdd_mul ((hwM.mono (F.le _) le_rfl).aestronglyMeasurable)
            (ae_of_all _ hwB))).const_mul _)
        intro ω
        change (max (U k ω) |S (k+1) ω|)^2 - (U k ω)^2 ≤
          2*((max (U k ω) |S (k+1) ω| - U k ω) * |S (k+1) ω|)
        rcases le_total |S (k+1) ω| (U k ω) with h | h
        · simp [max_eq_left h]
        · rw [max_eq_right h]; nlinarith only [sq_nonneg (|S (k+1) ω| - U k ω)]
      change _ ≤ ∫ ω, (U (k+1) ω - U k ω) * X ω ∂μ at hweight
      simp_rw [sub_mul] at hweight
      rw [integral_sub (hprod _) (hprod _)] at hweight
      linarith [ih (Nat.le_of_succ_le hk)]
  have hpoint : (∫ ω, 2 * (U J ω * X ω) ∂μ) ≤
      ∫ ω, (U J ω)^2 / 2 + 2 * (S J ω)^2 ∂μ := by
    apply integral_mono ((hprod J).const_mul _) (((huI J).integrable_sq.div_const _).add
      ((hsI J).integrable_sq.const_mul _))
    intro ω
    change 2 * (U J ω * |S J ω|) ≤ (U J ω)^2 / 2 + 2 * (S J ω)^2
    nlinarith only [sq_nonneg (U J ω-2*|S J ω|),sq_abs (S J ω)]
  rw [integral_const_mul,integral_add ((huI J).integrable_sq.div_const _) ((hsI J).integrable_sq.const_mul _),
    integral_div,integral_const_mul] at hpoint
  change (∫ ω, (U J ω)^2 ∂μ) ≤ 4 * ∫ ω, (S J ω)^2 ∂μ
  linarith [hpartial J le_rfl]

theorem abs_birthNoiseSum_le_max (D : SamplerData d) (n : ℕ) (f : Point d → ℝ)
    {k J : ℕ} (hk : k ≤ J) (ω : Noise D n) :
    |birthNoiseSum D n f k ω| ≤ birthNoiseMax D n f J ω := by
  induction J with
  | zero => simp [Nat.eq_zero_of_le_zero hk,birthNoiseMax,birthNoiseSum]
  | succ J ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | h
    · exact le_max_right _ _
    · exact (ih (Nat.le_of_lt_succ h)).trans (le_max_left _ _)

theorem abs_convex_grid_le {x y a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hx : |x| ≤ b) (hy : |y| ≤ b) : |(1-a)*x+a*y| ≤ b := by
  calc
    _ ≤ |(1-a)*x| + |a*y| := abs_add_le ..
    _ = (1-a)*|x| + a*|y| := by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha.2),abs_of_nonneg ha.1]
    _ ≤ (1-a)*b + a*b := by gcongr <;> linarith [ha.1,ha.2]
    _ = b := by ring

/-- The squared maximal innovation, with the physical fluctuation scaling, satisfies
G2T.46 uniformly through the ceiling count. -/
theorem integral_scaled_birthNoiseMax_sq_le (M : Model d) (n J : ℕ) {H : ℝ}
    (hH : 0 ≤ H) (hJ : J ≤ ⌈population n * H⌉₊) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ ω, (birthNoiseMax M.toSamplerData n f J ω / Real.sqrt (population n))^2
      ∂runLaw M.toSamplerData n) ≤
      4 * ((Real.exp ((2 : ℝ)^M.T * (2*H+1)) - 1) * ∫ x, f x ^ 2 ∂M.prior) := by
  have hN : 0 < population n := by unfold population; positivity
  have h := integral_scaled_birthNoiseSum_sq_le M n J hH hJ hf hb
  simp_rw [div_pow,Real.sq_sqrt hN.le] at h ⊢
  rw [integral_div] at h ⊢
  have hD := div_le_div_of_nonneg_right (integral_birthNoiseMax_sq_le_terminal M.toSamplerData n J hf hb) hN.le
  rw [mul_div_assoc] at hD
  linarith

/-- The supremum over an arbitrary collection of deterministic two-knot interpolants
is Borel in the finite array of knot values. -/
theorem measurable_grid_sup {K : ℕ} {ι : Type*} [Nonempty ι]
    (i j : ι → Fin (K+1)) (a : ι → ℝ) (ha : ∀ t, a t ∈ Icc (0 : ℝ) 1) :
    Measurable (fun v : Fin (K+1) → ℝ => ⨆ t, |(1-a t)*v (i t) + a t*v (j t)|) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup
  · intro v
    let B := Finset.univ.sup' Finset.univ_nonempty fun k => |v k|
    have hb (k) : |v k| ≤ B := Finset.le_sup' (fun k => |v k|) (Finset.mem_univ k)
    exact ⟨B, forall_mem_range.mpr fun t => abs_convex_grid_le (ha t) (hb _) (hb _)⟩
  · intro t
    exact Continuous.lowerSemicontinuous (by fun_prop)

private theorem grid_sup_sq_le_max (M : Model d) (n J : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {ι : Type*} [Nonempty ι] (i j : ι → Fin (J+1)) (a : ι → ℝ) (ha : ∀ t, a t ∈ Icc (0 : ℝ) 1) :
    let X (ω : Noise M.toSamplerData n) := ⨆ t, |(1-a t)*
      (birthNoiseSum M.toSamplerData n f (i t) ω / Real.sqrt (population n)) + a t*
      (birthNoiseSum M.toSamplerData n f (j t) ω / Real.sqrt (population n))|
    Integrable (fun ω => X ω ^ 2) (runLaw M.toSamplerData n) ∧
      (∫ ω, X ω ^ 2 ∂runLaw M.toSamplerData n) ≤
        ∫ ω, (birthNoiseMax M.toSamplerData n f J ω / Real.sqrt (population n)) ^ 2 ∂runLaw M.toSamplerData n := by
  intro X
  let D := M.toSamplerData
  let μ := runLaw D n
  let S := birthNoiseSum D n f
  let b := Real.sqrt (population n)
  have hN : 0 < population n := by unfold population; positivity
  have hpos : 0 < b := Real.sqrt_pos.mpr hN
  have hS := martingale_birthNoiseSum D n f hf ⟨B,hb⟩
  let V (ω : Noise D n) (k : Fin (J+1)) := S k ω / b
  let U (ω) := birthNoiseMax D n f J ω / b
  have hVM : Measurable V := Measurable.of_eval fun (k : Fin (J+1)) =>
    ((hS.stronglyAdapted k).measurable.mono ((completedFiltration D n).le _) le_rfl).div_const b
  have hXM : Measurable X := (measurable_grid_sup i j a ha).comp hVM
  have hvB (ω) (k : Fin (J+1)) : |V ω k| ≤ U ω := by
    change |S k ω / b| ≤ _
    rw [abs_div,abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (abs_birthNoiseSum_le_max _ _ _ (Nat.le_of_lt_succ k.isLt) _) hpos.le
  have hBound (ω) (t) : |(1-a t)*V ω (i t) + a t*V ω (j t)| ≤ U ω :=
    abs_convex_grid_le (ha t) (hvB _ _) (hvB _ _)
  have hXU (ω) : X ω ≤ U ω := ciSup_le (hBound ω)
  have hXn (ω) : 0 ≤ X ω := (abs_nonneg _).trans
    (le_ciSup (f := fun t => |(1-a t)*V ω (i t) + a t*V ω (j t)|)
      ⟨U ω,forall_mem_range.mpr (hBound ω)⟩ (Classical.arbitrary ι))
  have hUsq : Integrable (fun ω => U ω ^ 2) μ := by
    have hLp (k : ℕ) : MemLp (birthNoiseMax D n f k) 2 μ := by
      induction k with
      | zero => exact MemLp.zero
      | succ k ih =>
        have hs : MemLp (S (k+1)) 2 μ := memLp_finsetSum _ fun j _ =>
          MemLp.of_bound (integrable_birthInnovation D n j f hf ⟨B,hb⟩).aestronglyMeasurable _
            (ae_of_all _ (abs_birthInnovation_le D n j f hb))
        have hnorm := hs.norm
        simp only [Real.norm_eq_abs] at hnorm
        exact ih.sup hnorm
    simpa only [U,div_eq_mul_inv] using ((hLp J).mul_const b⁻¹).integrable_sq
  have hsq (ω) : X ω ^ 2 ≤ U ω ^ 2 := pow_le_pow_left₀ (hXn _) (hXU _) 2
  have hi := Integrable.mono' hUsq (hXM.pow_const 2).aestronglyMeasurable
    (ae_of_all μ fun ω => by simpa only [Real.norm_eq_abs, abs_sq] using hsq ω)
  exact ⟨hi,integral_mono hi hUsq hsq⟩

private theorem grid_sup_sq_moment (M : Model d) (n J : ℕ) {H : ℝ}
    (hH : 0 ≤ H) (hJ : J ≤ ⌈population n * H⌉₊) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {ι : Type*} [Nonempty ι] (i j : ι → Fin (J+1)) (a : ι → ℝ) (ha : ∀ t, a t ∈ Icc (0 : ℝ) 1) :
    let X (ω : Noise M.toSamplerData n) := ⨆ t, |(1-a t)*
      (birthNoiseSum M.toSamplerData n f (i t) ω / Real.sqrt (population n)) + a t*
      (birthNoiseSum M.toSamplerData n f (j t) ω / Real.sqrt (population n))|
    Integrable (fun ω => X ω ^ 2) (runLaw M.toSamplerData n) ∧
      (∫ ω, X ω ^ 2 ∂runLaw M.toSamplerData n) ≤
        4 * ((Real.exp ((2 : ℝ)^M.T * (2*H+1)) - 1) * ∫ x, f x ^ 2 ∂M.prior) := by
  obtain ⟨hI,hmax⟩ := grid_sup_sq_le_max M n J hf hb i j a ha
  exact ⟨hI,hmax.trans (integral_scaled_birthNoiseMax_sq_le M n J hH hJ hf hb)⟩

/-- G2T.46 and the completed-process line of G3.15, with the actual time supremum
and integrability under the original row law. -/
theorem completed_birth_source_sup_sq (M : Model d) (n : ℕ) {H : ℝ}
    (hH : 0 ≤ H) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let X := supError H (fun ω t => birthNoiseSum M.toSamplerData n f (completed n t) ω /
      Real.sqrt (population n))
    Integrable (fun ω => X ω ^ 2) (runLaw M.toSamplerData n) ∧
      (∫ ω, X ω ^ 2 ∂runLaw M.toSamplerData n) ≤
        4 * ((Real.exp ((2 : ℝ)^M.T * (2*H+1)) - 1) * ∫ x, f x ^ 2 ∂M.prior) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let J := completed n H
  have hN : 0 < population n := by unfold population; positivity
  let i (t : ClockInterval H) : Fin (J+1) := ⟨completed n t, Nat.lt_succ_of_le
    (Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 hN.le))⟩
  simpa only [supError,zero_mul,sub_zero,one_mul,add_zero,i] using
    grid_sup_sq_moment M n J hH (Nat.floor_le_ceil _) hf hb i i (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩)

/-- The intermediate G2T.46 bound for the completed-time supremum itself. The
right side averages the squared-test survivor predictions under the row law. -/
theorem completed_birth_source_sup_sq_le_predictions (M : Model d) (n : ℕ) {H : ℝ}
    (hH : 0 ≤ H) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let D := M.toSamplerData
    let X := supError H (fun ω t => birthNoiseSum D n f (completed n t) ω / Real.sqrt (population n))
    (∫ ω, X ω ^ 2 ∂runLaw D n) ≤ 4 * ∫ ω, (∑ k ∈ Finset.range ⌈population n * H⌉₊,
      survivorBirthMean D (live D n ω k) (ω.2 k).1 (fun x => f x^2)) / population n ∂runLaw D n := by
  intro D X
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let J := ⌈population n * H⌉₊
  have hN : 0 < population n := by unfold population; positivity
  let i (t : ClockInterval H) : Fin (J+1) := ⟨completed n t, Nat.lt_succ_of_le
    ((Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left t.2.2 hN.le)))⟩
  have hm : (∫ ω, X ω ^ 2 ∂runLaw D n) ≤ ∫ ω, (birthNoiseMax D n f J ω / Real.sqrt (population n))^2 ∂runLaw D n := by
    simpa only [X,D,supError,zero_mul,sub_zero,one_mul,add_zero,i] using
      (grid_sup_sq_le_max M n J hf hb i i (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩)).2
  apply hm.trans
  simp_rw [div_pow,Real.sq_sqrt hN.le]
  rw [integral_div,integral_div,mul_div_assoc']
  apply div_le_div_of_nonneg_right _ hN.le
  exact (integral_birthNoiseMax_sq_le_terminal D n J hf hb).trans
    (mul_le_mul_of_nonneg_left (integral_birthNoiseSum_sq_le_predictions D n J hf hb) (by norm_num))

/-- G3.15 for the interpolated birth source. At integral `NH` the ceiling event is
the last completed birth; at nonintegral `NH` its innovation receives the fractional weight. -/
theorem interpolated_birth_source_sup_sq (M : Model d) (n : ℕ) {H : ℝ}
    (hH : 0 ≤ H) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let X := supError H (fun ω t => Real.sqrt (population n) * birthNoiseAt M.toSamplerData n f t ω)
    Integrable (fun ω => X ω ^ 2) (runLaw M.toSamplerData n) ∧
      (∫ ω, X ω ^ 2 ∂runLaw M.toSamplerData n) ≤
        4 * ((Real.exp ((2 : ℝ)^M.T * (2*H+1)) - 1) * ∫ x, f x ^ 2 ∂M.prior) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let N := population n
  let J := ⌈N*H⌉₊
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hb' := Real.sqrt_pos.mpr hN
  have hb2 := Real.sq_sqrt hN.le
  let i (t : ClockInterval H) : Fin (J+1) := ⟨completed n t,Nat.lt_succ_of_le
    ((Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left t.2.2 hN.le)))⟩
  let j (t : ClockInterval H) : Fin (J+1) := ⟨⌈N*(t:ℝ)⌉₊,Nat.lt_succ_of_le
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left t.2.2 hN.le))⟩
  let a (t : ClockInterval H) := N*(t:ℝ) - completed n t
  have ha (t) : a t ∈ Icc (0:ℝ) 1 := by
    refine ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le t.2.1)), ?_⟩
    exact (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le
  let S := birthNoiseSum M.toSamplerData n f
  have he (ω) (t : ClockInterval H) : (1-a t) * (S (i t) ω / Real.sqrt N) +
      a t * (S (j t) ω / Real.sqrt N) = Real.sqrt N * birthNoiseAt M.toSamplerData n f t ω := by
    have hsplit : ⌈N*(t:ℝ)⌉₊ = completed n t ∨ ⌈N*(t:ℝ)⌉₊ = completed n t + 1 := by
      have h₁ := Nat.floor_le_ceil (N*(t:ℝ))
      have h₂ := Nat.ceil_le_floor_add_one (N*(t:ℝ))
      change ⌈N*(t:ℝ)⌉₊ = ⌊N*(t:ℝ)⌋₊ ∨ ⌈N*(t:ℝ)⌉₊ = ⌊N*(t:ℝ)⌋₊ + 1
      omega
    have scale (x : ℝ) : Real.sqrt N * (x/N) = x / Real.sqrt N := by
      field_simp
      nlinarith only [congrArg (x * ·) hb2]
    rw [birthNoiseAt,scale]
    change (1-a t)*(S (completed n t) ω / Real.sqrt N) + a t*(S ⌈N*(t:ℝ)⌉₊ ω / Real.sqrt N) = _
    rcases hsplit with h | h
    · have hex := Nat.le_ceil (N*(t:ℝ))
      rw [h] at hex
      have heq := hex.antisymm (Nat.floor_le (mul_nonneg hN.le t.2.1))
      have hzero : a t = 0 := sub_eq_zero.mpr heq
      change _ = (S (completed n t) ω + a t * _) / Real.sqrt N
      simp [hzero]
    · rw [h]
      change (1-a t)*(S (completed n t) ω / Real.sqrt N) +
          a t*(S (completed n t + 1) ω / Real.sqrt N) = (S (completed n t) ω + a t * _) / Real.sqrt N
      simp only [S,birthNoiseSum,Finset.sum_range_succ]
      ring
  have h := grid_sup_sq_moment M n J hH le_rfl hf hb i j a ha
  dsimp only [S,N] at he
  simpa only [he,supError] using h

/-- G2T.47 and the initial line of G3.15 under the actual row law, for any
square-integrable Borel representative. -/
theorem integral_initial_source_sq (D : SamplerData d) (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (h₂ : MemLp f 2 D.prior) :
    (∫ ω, (Real.sqrt (population n) * (liveMean D n ω 0 f - ∫ x, f x ∂D.prior))^2
        ∂runLaw D n) = variance f D.prior ∧
      variance f D.prior ≤ ∫ x, (f x)^2 ∂D.prior := by
  refine ⟨?_,variance_le_expectation_sq hf.aestronglyMeasurable⟩
  let μ := runLaw D n
  have hN : 0 < population n := by unfold population; positivity
  have hp (i : Label n) := (measurePreserving_initial_label D n i).hasLaw
  have hmean : (∫ ω, liveMean D n ω 0 f ∂μ) = ∫ x, f x ∂D.prior := by
    change (∫ ω : Noise D n, (∑ i, f (ω.1 i)) / population n ∂μ) = _
    have hi (i : Label n) : Integrable (fun ω : Noise D n => f (ω.1 i)) μ :=
      (hp i).integrable_comp (h₂.integrable (by norm_num))
    rw [integral_div, integral_finsetSum Finset.univ fun i _ => hi i]
    have he (i : Label n) : (∫ ω : Noise D n, f (ω.1 i) ∂μ) = ∫ x, f x ∂D.prior :=
      (hp i).integral_comp h₂.aestronglyMeasurable
    simp [he,Label,population,nsmul_eq_mul]
    field_simp
  have hm := (measurable_liveMean D n 0 hf).aemeasurable (μ := μ)
  have hv := covariance_initial_liveMean D n h₂ h₂
  rw [covariance_self hm,covariance_self hf.aemeasurable,variance_eq_integral hm,hmean] at hv
  simp_rw [mul_pow,Real.sq_sqrt hN.le]
  rw [integral_const_mul,hv]
  field_simp

end NestedSampling
