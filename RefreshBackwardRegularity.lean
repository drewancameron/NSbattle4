module

public import RefreshBackward
public import BackwardSeries
import ShellChartGluing
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Regularity of backward responses for ordered Markov moves

The product enters only through its pointwise contraction and its joint
Borel dependence on the cut, seed and terminal test. The shell term uses
the physical angular identity G2.21 for every interior mass. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
namespace NestedSampling
variable {d : ℕ} (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R)
include hRs

/-- A normalized physical shell bounds one generator by twice the test bound. -/
theorem abs_refreshBackwardGenerator_le (s : ℝ) {f : Point d → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (hτ : |tau M (r s) f| ≤ C) (x : Point d) :
    |refreshBackwardGenerator M Rs s f x| ≤ 2 * C := by
  have hC := (abs_nonneg (f x)).trans (hf x)
  by_cases hs : s = 0
  · simp [refreshBackwardGenerator, hs, hC]
  by_cases hx : M.mass x < r s
  · simp only [refreshBackwardGenerator, hs, ite_false, cutTest, hx, ite_true]
    have hK : |refreshProduct M Rs (r s) f x| ≤ C := abs_refreshProduct_le M Rs hRs (r s) hf x
    exact (abs_sub _ _).trans (by linarith)
  · simp [refreshBackwardGenerator, hs, cutTest, hx, hC]

/-- The depth of the composition controls its size on the time simplex. -/
theorem abs_refreshOrderedResponse_le
    {s t : ℝ} (hs : 0 ≤ s) {k : ℕ} {u : Fin k → ℝ} (hu : u ∈ timeSimplex k s t)
    {f : Point d → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) (x : Point d) :
    |refreshOrderedResponse M Rs u f x| ≤ 2 ^ k * C := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  have hunit (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) : tau M a (fun _ => 1) = 1 :=
    (M.tau_eq_massAngularTrace hm ⟨a,ha⟩ _).trans (M.massAngularTrace_one hm _)
  have fold_bound (l : List (Fin k)) (y : Point d) :
      |(l.foldr (fun i h => refreshBackwardGenerator M Rs (u i) h) f) y| ≤ 2 ^ l.length * C := by
    induction l generalizing y with
    | nil => simpa using hf y
    | cons i l ih =>
      have hi : 0 < u i := hs.trans_lt (hu.2 i).1
      have hr : r (u i) ∈ Ioo (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hi)⟩
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        abs_refreshBackwardGenerator_le M Rs hRs (u i) ih (abs_tau_le_of_unit M (hunit _ hr) ih) y
  simpa [refreshOrderedResponse] using fold_bound (List.finRange k) x

theorem abs_refreshBackwardTerm_le
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : Point d → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (k : ℕ) (x : Point d) :
    |refreshBackwardTerm M Rs t f k s x| ≤ C * ((2 * (t - s)) ^ k / k.factorial) := by
  cases k with
  | zero => simpa [refreshBackwardTerm] using hf x
  | succ k =>
    have hC := (abs_nonneg (f x)).trans (hf x)
    have h := norm_setIntegral_le_of_norm_le_const (f := fun u => refreshOrderedResponse M Rs u f x) (C := 2 ^ (k+1) * C) (timeSimplex_volume_lt_top (k+1) s t)
      (fun u hu => abs_refreshOrderedResponse_le M Rs hRs hs hu hf x)
    change |∫ u in timeSimplex (k+1) s t, refreshOrderedResponse M Rs u f x| ≤ _
    refine h.trans ((mul_le_mul_of_nonneg_left (timeSimplex_real_volume_le (k+1) hst)
      (by positivity : 0 ≤ (2 : ℝ) ^ (k+1) * C)).trans_eq ?_)
    rw [mul_pow]
    ring

/-- Positive input times suffice since every integration simplex lies there. -/
theorem measurable_refreshOrderedResponse_param {A : Type*} [MeasurableSpace A]
    {k : ℕ} {u : A → Fin k → ℝ} (hu : ∀ i, Measurable (fun v => u v i))
    (hpos : ∀ v i, 0 < u v i) {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : A × Point d => refreshOrderedResponse M Rs (u p.1) (f p.1) p.2) := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  let F (l : List (Fin k)) (v : A) :=
    l.foldr (fun i h => refreshBackwardGenerator M Rs (u v i) h) (f v)
  have hfold (l : List (Fin k)) : Measurable (Function.uncurry (F l)) := by
    induction l with
    | nil => exact hf
    | cons i l ih =>
      let a (v : A) : Ioo (0 : ℝ) 1 :=
        ⟨r (u v i), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hpos v i))⟩
      have ha : Measurable a := (Real.measurable_exp.comp (hu i).neg).subtype_mk
      have hb : Measurable (fun v => tau M (a v) (F l v)) := by
        simp_rw [M.tau_eq_massAngularTrace hm]
        exact M.measurable_massAngularTrace hm ha ih
      have hcut := measurableSet_lt (M.measurable_mass.comp measurable_snd)
        ((measurable_subtype_coe.comp ha).comp measurable_fst)
      have hK := measurable_refreshProduct_param M Rs hRs (measurable_subtype_coe.comp ha) ih
      change Measurable (fun p : A × Point d => refreshBackwardGenerator M Rs (u p.1 i) (F l p.1) p.2)
      simp only [refreshBackwardGenerator, (hpos _ i).ne', ite_false, cutTest]
      exact Measurable.ite hcut (hK.sub (hb.comp measurable_fst)) measurable_const
  exact hfold (List.finRange k)

/-- Joint Borel dependence on both times, the terminal family and the evaluation point.
Measurability itself does not require a uniform bound on the family. -/
theorem measurable_refreshBackward_param {A : Type*} [MeasurableSpace A]
    {s t : A → ℝ} (hs : Measurable s) (ht : Measurable t) (hs0 : ∀ y, 0 ≤ s y)
    {X : A → Point d} (hX : Measurable X) {f : A → Point d → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun y => refreshBackward M Rs (s y) (t y) (f y) (X y)) := by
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
    have hF := (measurable_refreshOrderedResponse_param M Rs hRs
      (u := fun p : B => v p.2) (fun i => (hv i).comp measurable_snd)
      (fun p i => hp p.2 i) hf').comp
      (measurable_id.prodMk (hX.comp measurable_fst))
    have hI := (hF.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)
    convert hI.measurable using 1
    funext y
    change (∫ u in timeSimplex (k+1) (s y) (t y), refreshOrderedResponse M Rs u (f y) (X y)) =
      ∫ u, S.indicator _ (y,u)
    have hset := measurableSet_timeSimplex (k+1) (s y) (t y)
    rw [← integral_indicator hset]
    apply integral_congr_ae (ae_of_all _ _)
    intro u
    by_cases hu : u ∈ timeSimplex (k+1) (s y) (t y)
    · have he : v u = u := by funext i; simp [v, (hs0 y).trans_lt (hu.2 i).1]
      simp [Set.indicator, S, hu, he]
    · simp [Set.indicator, S, hu]

/-- All deterministic backward regularity fields for a fixed ordered list,
including the empty list and either endpoint of the horizon. -/
theorem refreshBackwardRegular_of_model (H : ℝ) : refreshBackwardRegular M Rs H := by
  intro f hf hbounded s t hs hst _
  obtain ⟨C, hC⟩ := hbounded
  have hC0 := (abs_nonneg (f 0)).trans (hC 0)
  have hterm := abs_refreshBackwardTerm_le M Rs hRs hs hst hC
  let g (k : ℕ) := C * ((2 * (t-s)) ^ k / k.factorial)
  have hg : Summable g := (Real.summable_pow_div_factorial _).mul_left C
  refine ⟨measurable_refreshBackward_param M Rs hRs measurable_const measurable_const
    (fun _ => hs) measurable_id (f := fun _ => f) (hf.comp measurable_snd), ?_, ?_,
    fun x => hg.of_norm_bounded (fun k => hterm k x), tendstoUniformly_tsum_nat hg hterm⟩
  · refine ⟨∑' k, g k, fun u hu x => tsum_of_norm_bounded (f := fun k => refreshBackwardTerm M Rs t f k u x) hg.hasSum (fun k => ?_)⟩
    apply (abs_refreshBackwardTerm_le M Rs hRs (hs.trans hu.1) hu.2 hC k x).trans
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
    have hF := measurable_refreshOrderedResponse_param M Rs hRs hv hp
      (f := fun _ => f) (hf.comp measurable_snd)
    have hset := measurableSet_timeSimplex (k+1) s t
    have hfeq : EqOn (fun u => refreshOrderedResponse M Rs (v u) f x)
        (fun u => refreshOrderedResponse M Rs u f x) (timeSimplex (k+1) s t) :=
      fun u hu => by simp only [he u hu]
    apply IntegrableOn.congr_fun _ hfeq hset
    apply IntegrableOn.of_bound (timeSimplex_volume_lt_top _ _ _)
      ((hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (2 ^ (k+1) * C)
    apply (ae_restrict_iff' hset).mpr (ae_of_all _ _)
    intro u hu
    change |refreshOrderedResponse M Rs (v u) f x| ≤ _
    rw [he u hu]
    exact abs_refreshOrderedResponse_le M Rs hRs hs hu hC x

end NestedSampling
