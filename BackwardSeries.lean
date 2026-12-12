module

public import KernelInvariance
public import AngularTrace
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Preorder.Finite

/-! # Bounds and diagonal values for the ordered backward series -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

theorem timeSimplex_eq_empty_of_le (k : ℕ) {s t : ℝ} (h : t ≤ s) :
    timeSimplex (k + 1) s t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact (not_lt_of_ge h) (lt_trans (hu.2 0).1 (hu.2 0).2)

theorem backward_eq_of_le (M : Model d) {s t : ℝ} (hst : t ≤ s)
    (f : Point d → ℝ) : backward M s t f = f := by
  funext x
  unfold backward
  rw [tsum_eq_single 0]
  · rfl
  · intro k hk
    cases k with
    | zero => contradiction
    | succ k => simp [backwardTerm, timeSimplex_eq_empty_of_le k hst]

/-- A normalized physical shell bounds one generator by twice the test bound. -/
theorem abs_backwardGenerator_le (M : Model d) (s : ℝ) {f : Point d → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (hτ : |tau M (r s) f| ≤ C) (x : Point d) :
    |backwardGenerator M s f x| ≤ 2 * C := by
  have hC := (abs_nonneg (f x)).trans (hf x)
  by_cases hs : s = 0
  · simp [backwardGenerator, hs, hC]
  by_cases hx : M.mass x < r s
  · simp only [backwardGenerator, hs, ite_false, cutTest, hx, ite_true]
    have hK : |replacementTest M (r s) f x| ≤ C := abs_iterate_attemptTest_le M (r s) M.T hf x
    exact (abs_sub _ _).trans (by linarith)
  · simp [backwardGenerator, hs, cutTest, hx, hC]

theorem backward_converges_of_factorial_bound (M : Model d) (s t : ℝ) (f : Point d → ℝ)
    {C A : ℝ} (h : ∀ k x, |backwardTerm M t f k s x| ≤ C * (A ^ k / k.factorial)) :
    (∀ x, Summable (fun k => backwardTerm M t f k s x)) ∧
      TendstoUniformly (fun N x => ∑ k ∈ Finset.range N, backwardTerm M t f k s x)
        (backward M s t f) atTop := by
  have hsum := (Real.summable_pow_div_factorial A).mul_left C
  exact ⟨fun x => hsum.of_norm_bounded (fun k => h k x),
    tendstoUniformly_tsum_nat hsum h⟩

theorem abs_tau_le_of_unit (M : Model d) {a : ℝ} (hunit : tau M a (fun _ => 1) = 1)
    {f : Point d → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) : |tau M a f| ≤ C := by
  let w := fun x : Point d => M.p x / ‖gradient M.mass x‖
  let μ := (Measure.euclideanHausdorffMeasure (d - 1)).restrict {x : Point d | M.mass x = a}
  have hw : ∫ x, w x ∂μ = 1 := by simpa [tau, w, μ] using hunit
  have hi : Integrable w μ := by
    by_contra hn
    rw [integral_undef hn] at hw
    norm_num at hw
  have hw0 (x) : 0 ≤ w x := div_nonneg (M.p_pos x).le (norm_nonneg _)
  have h := norm_integral_le_of_norm_le (hi.const_mul C) (f := fun x => f x * w x)
    (ae_of_all μ fun x => by
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 x)]
        using mul_le_mul_of_nonneg_right (hf x) (hw0 x))
  simpa [tau, w, μ, integral_const_mul, hw, Real.norm_eq_abs] using h

/-- The depth of the composition controls its size on the time simplex. -/
theorem abs_orderedResponse_le_of_surface_unit (M : Model d)
    (hunit : ∀ a ∈ Ioo (0 : ℝ) 1, tau M a (fun _ => 1) = 1)
    {s t : ℝ} (hs : 0 ≤ s) {k : ℕ} {u : Fin k → ℝ} (hu : u ∈ timeSimplex k s t)
    {f : Point d → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) (x : Point d) :
    |orderedResponse M u f x| ≤ 2 ^ k * C := by
  have fold_bound (l : List (Fin k)) (y : Point d) :
      |(l.foldr (fun i h => backwardGenerator M (u i) h) f) y| ≤ 2 ^ l.length * C := by
    induction l generalizing y with
    | nil => simpa using hf y
    | cons i l ih =>
      have hi : 0 < u i := hs.trans_lt (hu.2 i).1
      have hr : r (u i) ∈ Ioo (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hi)⟩
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        abs_backwardGenerator_le M (u i) ih (abs_tau_le_of_unit M (hunit _ hr) ih) y
  simpa [orderedResponse] using fold_bound (List.finRange k) x


theorem measurableSet_timeSimplex (k : ℕ) (s t : ℝ) : MeasurableSet (timeSimplex k s t) := by
  have h : timeSimplex k s t =
      (⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i < j), {u | u i < u j}) ∩
      ⋂ i : Fin k, {u | s < u i ∧ u i < t} := by ext; simp [timeSimplex, StrictMono]
  rw [h]
  exact (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).inter
    (.iInter fun i => ((measurable_pi_apply i) isOpen_Ioo.measurableSet))

theorem timeSimplex_factorial_volume_le (k : ℕ) (s t : ℝ) :
    (k.factorial : ENNReal) * volume (timeSimplex k s t) ≤ ENNReal.ofReal (t - s) ^ k := by
  classical
  let region (p : Equiv.Perm (Fin k)) := (fun (u : Fin k → ℝ) i => u (p i)) ⁻¹' timeSimplex k s t
  have hmeas (p : Equiv.Perm (Fin k)) : MeasurableSet (region p) :=
    (Measurable.of_eval fun i => measurable_pi_apply (p i)) (measurableSet_timeSimplex k s t)
  have hvol (p : Equiv.Perm (Fin k)) : volume (region p) = volume (timeSimplex k s t) := by
    have he : (fun (u : Fin k → ℝ) i => u (p i)) =
        MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) p.symm := by
      funext u i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    unfold region
    rw [he]
    exact (volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) p.symm).measure_preimage
      (measurableSet_timeSimplex k s t).nullMeasurableSet
  have hdis : Pairwise (fun (p q : Equiv.Perm (Fin k)) => Disjoint (region p) (region q)) := by
    intro p q hpq
    apply Set.disjoint_left.mpr
    intro u hp hq
    have hp' : StrictMono (fun i => u (p i)) := hp.1
    have hq' : StrictMono (fun i => u (q i)) := hq.1
    have hmono : StrictMono (fun i => p.symm (q i)) := by
      intro i j hij
      apply hp'.lt_iff_lt.mp
      simpa using hq' hij
    apply hpq
    apply Equiv.ext
    intro i
    have hi := congrFun hmono.eq_id i
    simpa using (congrArg p hi).symm
  have hsub : (⋃ p : Equiv.Perm (Fin k), region p) ⊆ Set.pi univ (fun _ => Ioo s t) := by
    intro u hu i _
    obtain ⟨p, hp⟩ := mem_iUnion.mp hu
    simpa using hp.2 (p.symm i)
  have h := measure_mono hsub (μ := volume)
  rw [measure_iUnion hdis hmeas, Real.volume_pi_Ioo] at h
  simpa [hvol, tsum_fintype, nsmul_eq_mul, Fintype.card_perm] using h

theorem timeSimplex_volume_lt_top (k : ℕ) (s t : ℝ) :
    volume (timeSimplex k s t) < ⊤ := by
  have hsub : timeSimplex k s t ⊆ Icc (fun _ => s) (fun _ => t) :=
    fun _ hu => ⟨fun i => (hu.2 i).1.le, fun i => (hu.2 i).2.le⟩
  exact (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top

theorem timeSimplex_real_volume_le (k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    volume.real (timeSimplex k s t) ≤ (t - s) ^ k / k.factorial := by
  have h := ENNReal.toReal_mono (by finiteness) (timeSimplex_factorial_volume_le k s t)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < k.factorial)]
  simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hst), mul_comm] using h

theorem abs_backwardTerm_le_of_surface_unit (M : Model d)
    (hunit : ∀ a ∈ Ioo (0 : ℝ) 1, tau M a (fun _ => 1) = 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : Point d → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (k : ℕ) (x : Point d) :
    |backwardTerm M t f k s x| ≤ C * ((2 * (t - s)) ^ k / k.factorial) := by
  cases k with
  | zero => simpa [backwardTerm] using hf x
  | succ k =>
    have hC := (abs_nonneg (f x)).trans (hf x)
    have h := norm_setIntegral_le_of_norm_le_const (f := fun u => orderedResponse M u f x) (C := 2 ^ (k+1) * C) (timeSimplex_volume_lt_top (k+1) s t)
      (fun u hu => abs_orderedResponse_le_of_surface_unit M hunit hs hu hf x)
    change |∫ u in timeSimplex (k+1) s t, orderedResponse M u f x| ≤ _
    refine h.trans ((mul_le_mul_of_nonneg_left (timeSimplex_real_volume_le (k+1) hst)
      (by positivity : 0 ≤ (2 : ℝ) ^ (k+1) * C)).trans_eq ?_)
    rw [mul_pow]
    ring

private theorem measurable_param_attempt {A : Type*} [MeasurableSpace A] (M : Model d)
    {a : A → ℝ} (ha : Measurable a) {F : A → Point d → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : A × Point d => attemptTest M (a p.1) (F p.1) p.2) := by
  let b := fun z : (A × Point d) × Point d => z.1.1
  let x := fun z : (A × Point d) × Point d => z.1.2
  let y := fun z : (A × Point d) × Point d => x z + z.2
  have hb : Measurable b := measurable_fst.comp measurable_fst
  have hx : Measurable x := measurable_snd.comp measurable_fst
  have hy : Measurable y := hx.add measurable_snd
  have hp := M.p_smooth.continuous.measurable
  have hα : Measurable (fun z => massAcceptance M (a (b z)) (x z) (y z)) := Measurable.ite
    (measurableSet_lt (M.measurable_mass.comp hy) (ha.comp hb))
    (measurable_const.min ((hp.comp hy).div (hp.comp hx))) measurable_const
  have hpay : Measurable (fun z : (A × Point d) × Point d =>
      attemptPayoff M (a (b z)) (F (b z)) (x z, z.2)) :=
    (hα.mul (hF.comp (hb.prodMk hy))).add ((measurable_const.sub hα).mul (hF.comp (hb.prodMk hx)))
  simpa only [attemptTest_eq_integral] using
    (hpay.stronglyMeasurable.integral_prod_right' (ν := M.proposal)).measurable

private theorem measurable_param_replacement {A : Type*} [MeasurableSpace A] (M : Model d)
    {a : A → ℝ} (ha : Measurable a) {F : A → Point d → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : A × Point d => replacementTest M (a p.1) (F p.1) p.2) := by
  have h (k : ℕ) :
      Measurable (fun p : A × Point d => ((attemptTest M (a p.1))^[k] (F p.1)) p.2) := by
    induction k with
    | zero => exact hF
    | succ k ih =>
      simpa only [Function.iterate_succ_apply'] using
        measurable_param_attempt M ha (F := fun v => (attemptTest M (a v))^[k] (F v)) ih
  exact h M.T

/-- Borel dependence of the ordered integrand for parameter-dependent terminal tests at positive input times. -/
private theorem measurable_orderedResponse_param {A : Type*} [MeasurableSpace A]
    (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ B : ℝ, ∀ x, |g x| ≤ B) → tau M a g = M.massAngularTrace m a g)
    {k : ℕ} {u : A → Fin k → ℝ} (hu : ∀ i, Measurable (fun v => u v i))
    (hpos : ∀ v i, 0 < u v i) {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hC : ∀ y x, |f y x| ≤ C) :
    Measurable (fun p : A × Point d => orderedResponse M (u p.1) (f p.1) p.2) := by
  classical
  have hunit (a : Ioo (0 : ℝ) 1) : tau M a (fun _ => 1) = 1 :=
    (hτ a _ measurable_const ⟨1, fun _ => by norm_num⟩).trans (M.massAngularTrace_one hm a)
  let F (l : List (Fin k)) (v : A) :=
    l.foldr (fun i h => backwardGenerator M (u v i) h) (f v)
  have hfold (l : List (Fin k)) : Measurable (Function.uncurry (F l)) ∧
      ∀ v x, |F l v x| ≤ 2 ^ l.length * C := by
    induction l with
    | nil => exact ⟨hf, fun v x => by simpa [F] using hC v x⟩
    | cons i l ih =>
      let a (v : A) : Ioo (0 : ℝ) 1 :=
        ⟨r (u v i), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hpos v i))⟩
      have ha : Measurable a := (Real.measurable_exp.comp (hu i).neg).subtype_mk
      have hb : Measurable (fun v => tau M (a v) (F l v)) := by
        convert M.measurable_massAngularTrace hm ha ih.1 using 1
        funext v
        exact hτ _ _ ih.1.of_uncurry_left ⟨_, ih.2 v⟩
      constructor
      · have hcut := measurableSet_lt (M.measurable_mass.comp measurable_snd)
          ((measurable_subtype_coe.comp ha).comp measurable_fst)
        have hK := measurable_param_replacement M (measurable_subtype_coe.comp ha) ih.1
        change Measurable (fun p : A × Point d => backwardGenerator M (u p.1 i) (F l p.1) p.2)
        simp only [backwardGenerator, (hpos _ i).ne', ite_false, cutTest]
        apply Measurable.ite hcut _ measurable_const
        exact hK.sub (hb.comp measurable_fst)
      · intro v x
        simpa [F, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
          abs_backwardGenerator_le M (u v i) (ih.2 v)
            (abs_tau_le_of_unit M (hunit (a v)) (ih.2 v)) x
  exact (hfold (List.finRange k)).1

/-- Borel dependence of the ordered integrand when all input times are positive. -/
theorem measurable_orderedResponse_of_angular {A : Type*} [MeasurableSpace A]
    (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ B : ℝ, ∀ x, |g x| ≤ B) → tau M a g = M.massAngularTrace m a g)
    {k : ℕ} {u : A → Fin k → ℝ} (hu : ∀ i, Measurable (fun v => u v i))
    (hpos : ∀ v i, 0 < u v i) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Measurable (fun p : A × Point d => orderedResponse M (u p.1) f p.2) :=
  measurable_orderedResponse_param M hm hτ hu hpos (f := fun _ => f)
    (hf.comp measurable_snd) (fun _ => hC)

/-- Identification of physical boundary averages on bounded Borel tests suffices for every
field of deterministic backward regularity, on every finite horizon. -/
theorem backwardRegular_of_tau_eq_massAngularTrace (M : Model d) {m : Point d}
    (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ B : ℝ, ∀ x, |g x| ≤ B) → tau M a g = M.massAngularTrace m a g)
    (H : ℝ) : backwardRegular M H := by
  intro f hf hbounded s t hs hst _
  obtain ⟨C, hC⟩ := hbounded
  have hC0 := (abs_nonneg (f 0)).trans (hC 0)
  have hunit (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) : tau M a (fun _ => 1) = 1 :=
    (hτ ⟨a, ha⟩ _ measurable_const ⟨1, fun _ => by norm_num⟩).trans (M.massAngularTrace_one hm _)
  have hterm := abs_backwardTerm_le_of_surface_unit M hunit hs hst hC
  have hconv := backward_converges_of_factorial_bound M s t f hterm
  have hdata (k : ℕ) :
      Measurable (backwardTerm M t f (k+1) s) ∧
        ∀ x, IntegrableOn (fun u => orderedResponse M u f x) (timeSimplex (k+1) s t) := by
    let v (u : Fin (k+1) → ℝ) i := if 0 < u i then u i else 1
    have hv (i) : Measurable (fun u => v u i) := Measurable.ite
      (measurableSet_lt measurable_const (measurable_pi_apply i)) (measurable_pi_apply i) measurable_const
    have hp (u i) : 0 < v u i := by dsimp [v]; split <;> positivity
    have he (u : Fin (k+1) → ℝ) (hu : u ∈ timeSimplex (k+1) s t) : v u = u := by
      funext i
      simp [v, hs.trans_lt (hu.2 i).1]
    have hF := measurable_orderedResponse_of_angular M hm hτ hv hp hf hC
    have hset := measurableSet_timeSimplex (k+1) s t
    constructor
    · have hI := (hF.comp measurable_swap).stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (timeSimplex (k+1) s t))
      convert hI.measurable using 1
      funext x
      exact setIntegral_congr_fun hset (fun u hu => by simp [he u hu])
    · intro x
      have hfeq : EqOn (fun u => orderedResponse M (v u) f x)
          (fun u => orderedResponse M u f x) (timeSimplex (k+1) s t) :=
        fun u hu => by simp only [he u hu]
      apply IntegrableOn.congr_fun _ hfeq hset
      apply IntegrableOn.of_bound (timeSimplex_volume_lt_top _ _ _)
        ((hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (2 ^ (k+1) * C)
      apply (ae_restrict_iff' hset).mpr (ae_of_all _ _)
      intro u hu
      change |orderedResponse M (v u) f x| ≤ _
      rw [he u hu]
      exact abs_orderedResponse_le_of_surface_unit M hunit hs hu hC x
  refine ⟨?_, ?_, fun k => (hdata k).2, hconv⟩
  · apply Measurable.tsum
    intro k
    cases k with
    | zero => exact hf
    | succ k => exact (hdata k).1
  · let g (k : ℕ) := C * ((2 * (t-s)) ^ k / k.factorial)
    have hg : Summable g := (Real.summable_pow_div_factorial _).mul_left C
    refine ⟨∑' k, g k, fun u hu x => tsum_of_norm_bounded (f := fun k => backwardTerm M t f k u x) hg.hasSum (fun k => ?_)⟩
    apply (abs_backwardTerm_le_of_surface_unit M hunit (hs.trans hu.1) hu.2 hC k x).trans
    apply mul_le_mul_of_nonneg_left _ hC0
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith [hu.2])
      (by linarith [hu.1]) _) (by positivity)

/-- Joint measurability with a parameter-dependent terminal test, allowing
moving cuts in the two evidence projections. -/
theorem measurable_backward_param {A : Type*} [MeasurableSpace A]
    (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ B : ℝ, ∀ x, |g x| ≤ B) → tau M a g = M.massAngularTrace m a g)
    {s t : A → ℝ} (hs : Measurable s) (ht : Measurable t) (hs0 : ∀ y, 0 ≤ s y)
    {X : A → Point d} (hX : Measurable X) {f : A → Point d → ℝ}
    (hf : Measurable (Function.uncurry f)) {C : ℝ} (hC : ∀ y x, |f y x| ≤ C) :
    Measurable (fun y => backward M (s y) (t y) (f y) (X y)) := by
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
    have hF := (measurable_orderedResponse_param M hm hτ
      (u := fun p : B => v p.2) (fun i => (hv i).comp measurable_snd)
      (fun p i => hp p.2 i) hf' (fun p => hC p.1)).comp
      (measurable_id.prodMk (hX.comp measurable_fst))
    have hI := (hF.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)
    convert hI.measurable using 1
    funext y
    change (∫ u in timeSimplex (k+1) (s y) (t y), orderedResponse M u (f y) (X y)) =
      ∫ u, S.indicator _ (y,u)
    have hset := measurableSet_timeSimplex (k+1) (s y) (t y)
    rw [← integral_indicator hset]
    apply integral_congr_ae (ae_of_all _ _)
    intro u
    by_cases hu : u ∈ timeSimplex (k+1) (s y) (t y)
    · have he : v u = u := by funext i; simp [v, (hs0 y).trans_lt (hu.2 i).1]
      simp [Set.indicator, S, hu, he]
    · simp [Set.indicator, S, hu]

/-- The response is Borel also when both endpoints and the evaluation point vary.
This form applies to the backward tests in the birth covariance integral. -/
theorem measurable_backward_of_tau_eq_massAngularTrace {A : Type*} [MeasurableSpace A]
    (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ B : ℝ, ∀ x, |g x| ≤ B) → tau M a g = M.massAngularTrace m a g)
    {s t : A → ℝ} (hs : Measurable s) (ht : Measurable t) (hs0 : ∀ y, 0 ≤ s y)
    {X : A → Point d} (hX : Measurable X) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Measurable (fun y => backward M (s y) (t y) f (X y)) :=
  measurable_backward_param M hm hτ hs ht hs0 hX (f := fun _ => f)
    (hf.comp measurable_snd) (fun _ => hC)

/-- The entire deterministic regularity conjunct at the zero horizon. -/
theorem backwardRegular_zero (M : Model d) : backwardRegular M 0 := by
  intro f hf hbounded s t hs hst ht
  obtain ⟨C, hC⟩ := hbounded
  have hts : t ≤ s := ht.trans hs
  have hfactor : ∀ k x, |backwardTerm M t f k s x| ≤ C * ((0 : ℝ) ^ k / k.factorial) := by
    intro k x
    cases k with
    | zero => simpa [backwardTerm] using hC x
    | succ k => simp [backwardTerm, timeSimplex_eq_empty_of_le k hts]
  refine ⟨by simpa only [backward_eq_of_le M hts f] using hf, ⟨C, ?_⟩, ?_,
    backward_converges_of_factorial_bound M s t f hfactor⟩
  · intro u hu x
    simpa [backward_eq_of_le M (hts.trans hu.1) f] using hC x
  · intro k x
    simp [timeSimplex_eq_empty_of_le k hts]

end NestedSampling
