module

public import ParticleAdaptiveGenerator
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Full ordered response for a time-dependent Gaussian covariance

In G2T.31–33 every simplex coordinate now uses its own oracle schedule.
The earliest generator acts outermost. Retain both the walk and physical
shell terms at every depth for arbitrary bounded Borel terminal tests. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Filter
namespace ParticleReview
variable {d : ℕ} (M : Model d) (c C κ : ℝ)

/-- The earliest generator acts outermost on the terminal test. -/
def oracleOrderedResponse {k : ℕ} (u : Fin k → ℝ) (f : Point d → ℝ) : Point d → ℝ :=
  (List.finRange k).foldr (fun i h => oracleGenerator M c C κ (u i) h) f

/-- Integrate at each position against product Lebesgue measure on the ordered simplex. -/
def oracleBackwardTerm (t : ℝ) (f : Point d → ℝ) :
    ℕ → ℝ → Point d → ℝ
  | 0, _ => f
  | k + 1, s => fun x => ∫ u in timeSimplex (k + 1) s t, oracleOrderedResponse M c C κ u f x

def oracleBackward (s t : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∑' k, oracleBackwardTerm M c C κ t f k s x

def oracleBackwardRegular (H : ℝ) : Prop :=
  ∀ (f : Point d → ℝ), Measurable f → (∃ L : ℝ, ∀ x, |f x| ≤ L) →
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H →
    Measurable (oracleBackward M c C κ s t f) ∧
    (∃ B : ℝ, ∀ u ∈ Set.Icc s t, ∀ x, |oracleBackward M c C κ u t f x| ≤ B) ∧
    (∀ (k : ℕ) x, IntegrableOn (fun u => oracleOrderedResponse M c C κ u f x)
      (timeSimplex (k + 1) s t)) ∧
    (∀ x, Summable (fun k => oracleBackwardTerm M c C κ t f k s x)) ∧
    TendstoUniformly (fun N x => ∑ k ∈ Finset.range N, oracleBackwardTerm M c C κ t f k s x)
      (oracleBackward M c C κ s t f) atTop

/-- G2T.39–40, with independent initialization and births integrated through
the earlier observation time. -/
def oracleXiCov (t : ℝ) (f : Point d → ℝ) (v : ℝ) (g : Point d → ℝ) : ℝ :=
  testCov (fun h => ∫ x, h x ∂M.prior) (oracleBackward M c C κ 0 t f) (oracleBackward M c C κ 0 v g) +
  ∫ s in Set.Ioo 0 (min t v),
    testCov (fluidLiveMean M s) (oracleBackward M c C κ s t f) (oracleBackward M c C κ s v g)

theorem oracleBackward_eq_of_le {s t : ℝ} (hst : t ≤ s)
    (f : Point d → ℝ) : oracleBackward M c C κ s t f = f := by
  funext x
  unfold oracleBackward
  rw [tsum_eq_single 0]
  · rfl
  · intro k hk
    cases k with
    | zero => contradiction
    | succ k => simp [oracleBackwardTerm, timeSimplex_eq_empty_of_le k hst]

/-- The depth of the composition controls its size on the time simplex. -/
theorem abs_oracleOrderedResponse_le
    {s t : ℝ} (hs : 0 ≤ s) {k : ℕ} {u : Fin k → ℝ} (hu : u ∈ timeSimplex k s t)
    {f : Point d → ℝ} {L : ℝ} (hf : ∀ x, |f x| ≤ L) (x : Point d) :
    |oracleOrderedResponse M c C κ u f x| ≤ 2 ^ k * L := by
  have fold_bound (l : List (Fin k)) (y : Point d) :
      |(l.foldr (fun i h => oracleGenerator M c C κ (u i) h) f) y| ≤ 2 ^ l.length * L := by
    induction l generalizing y with
    | nil => simpa using hf y
    | cons i l ih =>
      have hi : 0 < u i := hs.trans_lt (hu.2 i).1
      have hr : r (u i) ∈ Ioo (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hi)⟩
      simpa [oracleGenerator, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        abs_refreshBackwardGenerator_le M _ (gaussianSchedule M (oracleFit M c C κ (u i))).markov_moves
          (u i) ih (abs_tau_le_of_unit M (surface_unit_of_model M _ hr) ih) y
  simpa [oracleOrderedResponse] using fold_bound (List.finRange k) x

theorem abs_oracleBackwardTerm_le
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : Point d → ℝ} {L : ℝ}
    (hf : ∀ x, |f x| ≤ L) (k : ℕ) (x : Point d) :
    |oracleBackwardTerm M c C κ t f k s x| ≤ L * ((2 * (t - s)) ^ k / k.factorial) := by
  cases k with
  | zero => simpa [oracleBackwardTerm] using hf x
  | succ k =>
    have hC := (abs_nonneg (f x)).trans (hf x)
    have h := norm_setIntegral_le_of_norm_le_const (f := fun u => oracleOrderedResponse M c C κ u f x) (C := 2 ^ (k+1) * L) (timeSimplex_volume_lt_top (k+1) s t)
      (fun u hu => abs_oracleOrderedResponse_le M c C κ hs hu hf x)
    change |∫ u in timeSimplex (k+1) s t, oracleOrderedResponse M c C κ u f x| ≤ _
    refine h.trans ((mul_le_mul_of_nonneg_left (timeSimplex_real_volume_le (k+1) hst)
      (by positivity : 0 ≤ (2 : ℝ) ^ (k+1) * L)).trans_eq ?_)
    rw [mul_pow]
    ring

/-- Positive input times suffice since every integration simplex lies there. -/
theorem measurable_oracleOrderedResponse_param {A : Type*} [MeasurableSpace A]
    {k : ℕ} {u : A → Fin k → ℝ} (hu : ∀ i, Measurable (fun v => u v i))
    (hpos : ∀ v i, 0 < u v i) {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : A × Point d => oracleOrderedResponse M c C κ (u p.1) (f p.1) p.2) := by
  let F (l : List (Fin k)) (v : A) :=
    l.foldr (fun i h => oracleGenerator M c C κ (u v i) h) (f v)
  have hfold (l : List (Fin k)) : Measurable (Function.uncurry (F l)) := by
    induction l with
    | nil => exact hf
    | cons i l ih =>
      exact measurable_oracleGenerator_param M c C κ (u := fun v => u v i) (hu i)
        (fun v => hpos v i) ih
  exact hfold (List.finRange k)

/-- Joint Borel dependence on both times, the terminal family and the evaluation point.
Measurability itself does not require a uniform bound on the family. -/
theorem measurable_oracleBackward_param {A : Type*} [MeasurableSpace A]
    {s t : A → ℝ} (hs : Measurable s) (ht : Measurable t) (hs0 : ∀ y, 0 ≤ s y)
    {X : A → Point d} (hX : Measurable X) {f : A → Point d → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun y => oracleBackward M c C κ (s y) (t y) (f y) (X y)) := by
  apply Measurable.tsum
  intro k
  cases k with
  | zero => exact hf.comp (measurable_id.prodMk hX)
  | succ k =>
    let v (u : Fin (k+1) → ℝ) i := if 0 < u i then u i else 1
    have hv (i) : Measurable (fun u => v u i) := Measurable.ite
      (measurableSet_lt measurable_const (measurable_pi_apply i)) (measurable_pi_apply i) measurable_const
    have hp (u i) : 0 < v u i := by dsimp [v]; split <;> positivity
    let S := {p : A × (Fin (k+1) → ℝ) | p.2 ∈ timeSimplex (k+1) (s p.1) (t p.1)}
    have hS : MeasurableSet S := by
      have he : S = (⋂ i : Fin (k+1), ⋂ j : Fin (k+1), ⋂ (_ : i < j),
          {p | p.2 i < p.2 j}) ∩ ⋂ i, {p | s p.1 < p.2 i ∧ p.2 i < t p.1} := by
        ext; simp [S, timeSimplex, StrictMono]
      rw [he]
      have heval (i : Fin (k+1)) : Measurable (fun p : A × (Fin (k+1) → ℝ) => p.2 i) :=
        (measurable_pi_apply i).comp measurable_snd
      exact (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ =>
        measurableSet_lt (heval i) (heval j)).inter (.iInter fun i =>
          (measurableSet_lt (hs.comp measurable_fst) (heval i)).inter
          (measurableSet_lt (heval i) (ht.comp measurable_fst)))
    let B := A × (Fin (k+1) → ℝ)
    have hf' : Measurable (Function.uncurry (fun p : B => f p.1)) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hF := (measurable_oracleOrderedResponse_param M c C κ
      (u := fun p : B => v p.2) (fun i => (hv i).comp measurable_snd)
      (fun p i => hp p.2 i) hf').comp
      (measurable_id.prodMk (hX.comp measurable_fst))
    have hI := (hF.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)
    convert hI.measurable using 1
    funext y
    change (∫ u in timeSimplex (k+1) (s y) (t y), oracleOrderedResponse M c C κ u (f y) (X y)) =
      ∫ u, S.indicator _ (y,u)
    have hset := measurableSet_timeSimplex (k+1) (s y) (t y)
    rw [← integral_indicator hset]
    apply integral_congr_ae (ae_of_all _ _)
    intro u
    by_cases hu : u ∈ timeSimplex (k+1) (s y) (t y)
    · have he : v u = u := by funext i; simp [v, (hs0 y).trans_lt (hu.2 i).1]
      simp [Set.indicator, S, hu, he]
    · simp [Set.indicator, S, hu]

/-- Regularity on the entire time triangle, including both endpoints. -/
theorem oracleBackwardRegular_of_model (H : ℝ) : oracleBackwardRegular M c C κ H := by
  intro f hf hbounded s t hs hst _
  obtain ⟨L, hC⟩ := hbounded
  have hC0 := (abs_nonneg (f 0)).trans (hC 0)
  have hterm := abs_oracleBackwardTerm_le M c C κ hs hst hC
  let g (k : ℕ) := L * ((2 * (t-s)) ^ k / k.factorial)
  have hg : Summable g := (Real.summable_pow_div_factorial _).mul_left L
  refine ⟨measurable_oracleBackward_param M c C κ measurable_const measurable_const
    (fun _ => hs) measurable_id (f := fun _ => f) (hf.comp measurable_snd), ?_, ?_,
    fun x => hg.of_norm_bounded (fun k => hterm k x), tendstoUniformly_tsum_nat hg hterm⟩
  · refine ⟨∑' k, g k, fun u hu x => tsum_of_norm_bounded (f := fun k => oracleBackwardTerm M c C κ t f k u x) hg.hasSum (fun k => ?_)⟩
    apply (abs_oracleBackwardTerm_le M c C κ (hs.trans hu.1) hu.2 hC k x).trans
    apply mul_le_mul_of_nonneg_left _ hC0
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith [hu.2])
      (by linarith [hu.1]) _) (by positivity)
  · intro k x
    let v (u : Fin (k+1) → ℝ) i := if 0 < u i then u i else 1
    have hv (i) : Measurable (fun u => v u i) := Measurable.ite
      (measurableSet_lt measurable_const (measurable_pi_apply i)) (measurable_pi_apply i) measurable_const
    have hp (u i) : 0 < v u i := by dsimp [v]; split <;> positivity
    have he (u : Fin (k+1) → ℝ) (hu : u ∈ timeSimplex (k+1) s t) : v u = u := by
      funext i
      simp [v, hs.trans_lt (hu.2 i).1]
    have hF := measurable_oracleOrderedResponse_param M c C κ hv hp
      (f := fun _ => f) (hf.comp measurable_snd)
    have hset := measurableSet_timeSimplex (k+1) s t
    have hfeq : EqOn (fun u => oracleOrderedResponse M c C κ (v u) f x)
        (fun u => oracleOrderedResponse M c C κ u f x) (timeSimplex (k+1) s t) :=
      fun u hu => by simp only [he u hu]
    apply IntegrableOn.congr_fun _ hfeq hset
    apply IntegrableOn.of_bound (timeSimplex_volume_lt_top _ _ _)
      ((hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (2 ^ (k+1) * L)
    apply (ae_restrict_iff' hset).mpr (ae_of_all _ _)
    intro u hu
    change |oracleOrderedResponse M c C κ (v u) f x| ≤ _
    rw [he u hu]
    exact abs_oracleOrderedResponse_le M c C κ hs hu hC x

/-- The factorial bound summed on the physical shell, uniformly in position. -/
theorem abs_oracleBackward_le_exp {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} {L : ℝ} (hb : ∀ x, |f x| ≤ L) (x : Point d) :
    |oracleBackward M c C κ s t f x| ≤ L * Real.exp (2 * (t-s)) := by
  have h := abs_oracleBackwardTerm_le M c C κ hs hst hb
  have hsum := (Real.summable_pow_div_factorial (2*(t-s))).mul_left L
  apply (tsum_of_norm_bounded (f := fun k => oracleBackwardTerm M c C κ t f k s x) hsum.hasSum
    (fun k => h k x)).trans_eq
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem oracleBackward_test_measurable_bound {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {L : ℝ} (hb : ∀ x, |f x| ≤ L) :
    Measurable (oracleBackward M c C κ s t f) ∧ ∀ x, |oracleBackward M c C κ s t f x| ≤ L * Real.exp (2*(t-s)) :=
  ⟨(oracleBackwardRegular_of_model M c C κ t f hf ⟨L,hb⟩ s t hs hst le_rfl).1,
    abs_oracleBackward_le_exp M c C κ hs hst hb⟩

end ParticleReview
