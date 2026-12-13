module

public import EvidenceCutOperator
public import EvidencePositiveEvolution

/-! # Positive ordered evolution along Borel mass curves (C1, 22–23) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- A finite composition indexed in chronological order, with the earliest cut
as the outermost operator. The masses need not be ordered. -/
def curveWord (M : Model d) {k : ℕ} (v : Fin k → ℝ) (l : List (Fin k))
    (f : Point d → ℝ) : Point d → ℝ :=
  l.foldr (fun i h => cutTest M (v i) (replacementTest M (v i) h)) f

def curveEvolutionTerm (M : Model d) (a : ℝ → ℝ) (s t : ℝ) (f : Point d → ℝ) :
    ℕ → Point d → ℝ
  | 0 => f
  | k + 1 => fun x => ∫ u in timeSimplex (k+1) s t,
      curveWord M (a ∘ u) (List.finRange (k+1)) f x

def curveEvolution (M : Model d) (a : ℝ → ℝ) (s t : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∑' k, curveEvolutionTerm M a s t f k x

theorem curveEvolution_eq_positiveEvolution (M : Model d) (s t : ℝ) (f : Point d → ℝ) :
    curveEvolution M r s t f = positiveEvolution M s t f := by
  funext x
  apply tsum_congr
  intro k
  cases k <;> rfl

private theorem measurable_curve_attempt {A : Type*} [MeasurableSpace A] (M : Model d)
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

theorem measurable_curve_replacement {A : Type*} [MeasurableSpace A] (M : Model d)
    {a : A → ℝ} (ha : Measurable a) {F : A → Point d → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : A × Point d => replacementTest M (a p.1) (F p.1) p.2) := by
  have h (k : ℕ) :
      Measurable (fun p : A × Point d => ((attemptTest M (a p.1))^[k] (F p.1)) p.2) := by
    induction k with
    | zero => exact hF
    | succ k ih =>
      simpa only [Function.iterate_succ_apply'] using
        measurable_curve_attempt M ha (F := fun v => (attemptTest M (a v))^[k] (F v)) ih
  exact h M.T

theorem measurable_curveWord_param {A : Type*} [MeasurableSpace A] (M : Model d)
    {k : ℕ} {v : A → Fin k → ℝ} (hv : ∀ i, Measurable (fun y => v y i))
    (l : List (Fin k)) {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : A × Point d => curveWord M (v p.1) l (f p.1) p.2) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    exact Measurable.ite
      (measurableSet_lt (M.measurable_mass.comp measurable_snd) ((hv i).comp measurable_fst))
      (measurable_curve_replacement M (hv i) (F := fun y => curveWord M (v y) l (f y)) ih)
      measurable_const

theorem measurable_curveEvolutionTerm_param {A : Type*} [MeasurableSpace A]
    (M : Model d) {a : A → ℝ → ℝ} (ha : Measurable (Function.uncurry a))
    {s t : A → ℝ} (hs : Measurable s) (ht : Measurable t)
    {X : A → Point d} (hX : Measurable X) {f : A → Point d → ℝ}
    (hf : Measurable (Function.uncurry f)) (k : ℕ) :
    Measurable (fun y => curveEvolutionTerm M (a y) (s y) (t y) (f y) k (X y)) := by
  cases k with
  | zero => exact hf.comp (measurable_id.prodMk hX)
  | succ k =>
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
    have hF := (measurable_curveWord_param M (v := fun p : B => a p.1 ∘ p.2)
      (fun i => ha.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
      (List.finRange (k+1)) hf').comp (measurable_id.prodMk (hX.comp measurable_fst))
    have hI := (hF.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)
    convert hI.measurable using 1
    funext y
    simp only [curveEvolutionTerm]
    rw [← integral_indicator (measurableSet_timeSimplex _ _ _)]
    apply integral_congr_ae (ae_of_all _ _)
    intro u
    have hsu : (y,u) ∈ S ↔ u ∈ timeSimplex (k+1) (s y) (t y) := Iff.rfl
    by_cases hu : u ∈ timeSimplex (k+1) (s y) (t y)
    · rw [indicator_of_mem hu, indicator_of_mem (hsu.mpr hu)]
      rfl
    · rw [indicator_of_notMem hu, indicator_of_notMem (mt hsu.mp hu)]

/-- Joint Borel dependence, including the calibration parameter and terminal test. -/
theorem measurable_curveEvolution_param {A : Type*} [MeasurableSpace A]
    (M : Model d) {a : A → ℝ → ℝ} (ha : Measurable (Function.uncurry a))
    {s t : A → ℝ} (hs : Measurable s) (ht : Measurable t)
    {X : A → Point d} (hX : Measurable X) {f : A → Point d → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun y => curveEvolution M (a y) (s y) (t y) (f y) (X y)) :=
  Measurable.tsum (measurable_curveEvolutionTerm_param M ha hs ht hX hf)

theorem abs_curveWord_le (M : Model d) {k : ℕ} (v : Fin k → ℝ) (l : List (Fin k))
    {f : Point d → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) (x : Point d) :
    |curveWord M v l f x| ≤ B := by
  induction l generalizing x with
  | nil => exact hf x
  | cons i l ih =>
    change |cutTest M (v i) (replacementTest M (v i) (curveWord M v l f)) x| ≤ B
    unfold cutTest
    split
    · exact abs_iterate_attemptTest_le M _ M.T ih x
    · simpa using (abs_nonneg _).trans (hf x)

/-- No factor of two is needed at any depth of the positive evolution. -/
theorem abs_curveEvolutionTerm_le (M : Model d) {a : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    {f : Point d → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) (k : ℕ) (x : Point d) :
    |curveEvolutionTerm M a s t f k x| ≤ C * ((t - s) ^ k / k.factorial) := by
  cases k with
  | zero => simpa [curveEvolutionTerm] using hf x
  | succ k =>
    have hC := (abs_nonneg (f x)).trans (hf x)
    have h := norm_setIntegral_le_of_norm_le_const
      (f := fun u => curveWord M (a ∘ u) (List.finRange (k+1)) f x) (C := C)
      (timeSimplex_volume_lt_top (k+1) s t) (fun u _ => abs_curveWord_le M (a ∘ u) _ hf x)
    exact h.trans (mul_le_mul_of_nonneg_left (timeSimplex_real_volume_le (k+1) hst) hC)

/-- C1 (8), including bounded tests without a terminal support restriction. -/
theorem abs_curveEvolution_le_exp (M : Model d) {a : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    {f : Point d → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) (x : Point d) :
    |curveEvolution M a s t f x| ≤ C * Real.exp (t - s) := by
  have hsum := (Real.summable_pow_div_factorial (t-s)).mul_left C
  apply (tsum_of_norm_bounded (f := fun k => curveEvolutionTerm M a s t f k x)
    hsum.hasSum (fun k => abs_curveEvolutionTerm_le M hst hf k x)).trans_eq
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem curveWord_measurable (M : Model d) {k : ℕ} (v : Fin k → ℝ)
    (l : List (Fin k)) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (curveWord M v l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    exact Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
      (measurable_iterate_attemptTest M (v i) M.T ih) measurable_const

private theorem curveStep (M : Model d) {a b δ : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hab : |a-b| ≤ δ) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B : ℝ} (hF : ∀ x, |f x| ≤ B)
    (hG : ∀ x, |g x| ≤ B) :
    (∫ x, |cutTest M a (replacementTest M a f) x -
      cutTest M b (replacementTest M b g) x| ∂M.prior) ≤
      (∫ x, |f x - g x| ∂M.prior) + (1+2*M.T)*B*δ := by
  let P (v : ℝ) (h : Point d → ℝ) := cutTest M v (replacementTest M v h)
  have hi {v : ℝ} (hv : v ∈ Icc 0 1) {h : Point d → ℝ} (hm : Measurable h)
      (hH : ∀ x, |h x| ≤ B) : Integrable (P v h) M.prior := by
    obtain ⟨hm',hh'⟩ := wordTest_measurable_bound M hm hH [.inflow ⟨v,hv⟩]
    exact .of_bound hm'.aestronglyMeasurable B (ae_of_all _ hh')
  have hi₁ := ((hi ha hf hF).sub (hi ha hg hG)).abs
  have hi₂ := ((hi ha hg hG).sub (hi hb hg hG)).abs
  have hB := (abs_nonneg _).trans (hF 0)
  calc
    _ ≤ (∫ x, |P a f x - P a g x| ∂M.prior) + ∫ x, |P a g x - P b g x| ∂M.prior := by
      erw [← integral_add hi₁ hi₂]
      exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi₁.add hi₂)
        (ae_of_all _ fun x => abs_sub_le _ (P a g x) _)
    _ ≤ _ := by
      refine add_le_add ?_ ((integral_abs_cut_replacementTest_sub_le M ha hb hg hG).trans
        (mul_le_mul_of_nonneg_left hab (by positivity)))
      have h := integral_abs_wordOp_le M (.inflow ⟨a,ha⟩) (hf.sub hg)
        (B := B+B) (fun x => (abs_sub _ _).trans (add_le_add (hF x) (hG x)))
      change (∫ x, |wordTest M (fun y => f y - g y) [.inflow ⟨a,ha⟩] x| ∂M.prior) ≤ _ at h
      rw [wordOp_sub M _ hf hg hF hG] at h
      exact h

/-- Finite-word telescoping. Each changed letter contributes once, and the
difference between terminal tests persists with coefficient one. -/
theorem integral_abs_curveWord_sub_le (M : Model d) {k : ℕ} {v w : Fin k → ℝ}
    {δ : ℝ} (hw : ∀ i, v i ∈ Icc 0 1 ∧ w i ∈ Icc 0 1 ∧ |v i - w i| ≤ δ)
    (l : List (Fin k)) {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ} (hF : ∀ x, |f x| ≤ B) (hG : ∀ x, |g x| ≤ B) :
    (∫ x, |curveWord M v l f x - curveWord M w l g x| ∂M.prior) ≤
      (∫ x, |f x - g x| ∂M.prior) + l.length * ((1+2*M.T)*B*δ) := by
  induction l with
  | nil => simp [curveWord]
  | cons i l ih =>
    obtain ⟨ha,hb,hab⟩ := hw i
    refine (curveStep M ha hb hab (curveWord_measurable M v l hf) (curveWord_measurable M w l hg)
      (abs_curveWord_le M v l hF) (abs_curveWord_le M w l hG)).trans ?_
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul (↑l.length : ℝ) 1, one_mul, ← add_assoc]
    exact add_le_add ih le_rfl

/-- Integrate an almost-everywhere prior L¹ estimate over a finite parameter law. -/
theorem integral_abs_curve_average_sub_le {A : Type*} [MeasurableSpace A]
    (M : Model d) (ν : Measure A) [IsFiniteMeasure ν] {F G : A → Point d → ℝ}
    (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    {B : ℝ} (hF : ∀ a x, |F a x| ≤ B) (hG : ∀ a x, |G a x| ≤ B)
    {C : ℝ} (h : ∀ᵐ a ∂ν, (∫ x, |F a x - G a x| ∂M.prior) ≤ C) :
    (∫ x, |(∫ a, F a x ∂ν) - ∫ a, G a x ∂ν| ∂M.prior) ≤ C * ν.real univ := by
  have hi : Integrable (Function.uncurry fun a x => |F a x - G a x|) (ν.prod M.prior) :=
    ((Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun p => hF p.1 p.2)).sub
      (.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun p => hG p.1 p.2))).abs
  calc
    _ ≤ ∫ x, ∫ a, |F a x - G a x| ∂ν ∂M.prior := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi.integral_prod_right
        (ae_of_all _ fun x => ?_)
      change |(∫ a, F a x ∂ν) - ∫ a, G a x ∂ν| ≤ ∫ a, |F a x - G a x| ∂ν
      erw [← integral_sub
        (.of_bound (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
          (ae_of_all _ fun a => hF a x))
        (.of_bound (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
          (ae_of_all _ fun a => hG a x))]
      exact abs_integral_le_integral_abs
    _ = ∫ a, ∫ x, |F a x - G a x| ∂M.prior ∂ν := (integral_integral_swap hi).symm
    _ ≤ ∫ _a, C ∂ν := integral_mono_ae hi.integral_prod_left (integrable_const _) h
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

theorem integral_abs_curveEvolutionTerm_sub_le (M : Model d) {a b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) {s t δ : ℝ} (hst : s ≤ t) (hδ : 0 ≤ δ)
    (hcut : ∀ u ∈ Ioo s t, a u ∈ Icc 0 1 ∧ b u ∈ Icc 0 1 ∧ |a u - b u| ≤ δ)
    {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ} (hF : ∀ x, |f x| ≤ B) (hG : ∀ x, |g x| ≤ B) (k : ℕ) :
    (∫ x, |curveEvolutionTerm M a s t f k x - curveEvolutionTerm M b s t g k x| ∂M.prior) ≤
      ((∫ x, |f x - g x| ∂M.prior) + k * ((1+2*M.T)*B*δ)) * ((t-s)^k / k.factorial) := by
  cases k with
  | zero => simp [curveEvolutionTerm]
  | succ k =>
    let ν := volume.restrict (timeSimplex (k+1) s t)
    have : IsFiniteMeasure ν := ⟨by simpa [ν] using timeSimplex_volume_lt_top (k+1) s t⟩
    let l := List.finRange (k+1)
    let F (u : Fin (k+1) → ℝ) := curveWord M (a ∘ u) l f
    let G (u : Fin (k+1) → ℝ) := curveWord M (b ∘ u) l g
    have hFm : Measurable (Function.uncurry F) := measurable_curveWord_param M
      (v := fun u : Fin (k+1) → ℝ => a ∘ u) (fun i => ha.comp (measurable_pi_apply i)) l
      (f := fun _ => f) (hf.comp measurable_snd)
    have hGm : Measurable (Function.uncurry G) := measurable_curveWord_param M
      (v := fun u : Fin (k+1) → ℝ => b ∘ u) (fun i => hb.comp (measurable_pi_apply i)) l
      (f := fun _ => g) (hg.comp measurable_snd)
    let C := (∫ x, |f x - g x| ∂M.prior) + ((k+1 : ℕ) : ℝ) * ((1+2*M.T)*B*δ)
    have h : ∀ᵐ u ∂ν, (∫ x, |F u x - G u x| ∂M.prior) ≤ C := by
      filter_upwards [ae_restrict_mem (measurableSet_timeSimplex (k+1) s t)] with u hu
      simpa only [F, G, C, l, List.length_finRange] using integral_abs_curveWord_sub_le M
        (v := a ∘ u) (w := b ∘ u) (fun i => hcut (u i) (hu.2 i)) l hf hg hF hG
    refine (integral_abs_curve_average_sub_le M ν hFm hGm
      (fun u => abs_curveWord_le M (a ∘ u) l hF) (fun u => abs_curveWord_le M (b ∘ u) l hG) h).trans ?_
    have hB := (abs_nonneg _).trans (hF 0)
    have hC : 0 ≤ C := add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
    apply mul_le_mul_of_nonneg_left _ hC
    simpa [ν, Measure.real] using timeSimplex_real_volume_le (k+1) hst

private theorem curve_majorant_hasSum (D E z : ℝ) :
    HasSum (fun k : ℕ => (D + k * E) * (z^k / k.factorial))
      (Real.exp z * (D + z * E)) := by
  have hex : HasSum (fun k : ℕ => z^k / k.factorial) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial z).hasSum
  have hx : HasSum (fun k : ℕ => (k : ℝ) * (z^k / k.factorial)) (Real.exp z * z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine (hex.mul_right z).congr_fun fun k => ?_
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [mul_add, ← mul_assoc]
  refine ((hex.mul_right D).add (hx.mul_right E)).congr_fun fun k => ?_
  ring

/-- Uniform-error version of C1 (22) together with (23). Only values strictly
between the endpoints matter. No monotonicity or continuity is required. -/
theorem integral_abs_curveEvolution_sub_le (M : Model d) {a b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) {s t δ : ℝ} (hst : s ≤ t) (hδ : 0 ≤ δ)
    (hcut : ∀ u ∈ Ioo s t, a u ∈ Icc 0 1 ∧ b u ∈ Icc 0 1 ∧ |a u - b u| ≤ δ)
    {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ} (hF : ∀ x, |f x| ≤ B) (hG : ∀ x, |g x| ≤ B) :
    (∫ x, |curveEvolution M a s t f x - curveEvolution M b s t g x| ∂M.prior) ≤
      Real.exp (t-s) * ((∫ x, |f x - g x| ∂M.prior) + (t-s) * ((1+2*M.T)*B*δ)) := by
  let F := curveEvolutionTerm M a s t f
  let G := curveEvolutionTerm M b s t g
  let U := fun k x => |F k x - G k x|
  have hm {v : ℝ → ℝ} (hv : Measurable v) {p : Point d → ℝ} (hp : Measurable p) (k : ℕ) :
      Measurable (curveEvolutionTerm M v s t p k) :=
    measurable_curveEvolutionTerm_param M (a := fun _ => v) (hv.comp measurable_snd)
      (s := fun _ => s) (t := fun _ => t) measurable_const measurable_const measurable_id
      (f := fun _ => p) (hp.comp measurable_snd) k
  have hU (k) : Measurable (U k) :=
    continuous_abs.measurable.comp ((hm ha hf k).sub (hm hb hg k))
  have hbound (k x) : ‖U k x‖ ≤ (B+B) * ((t-s)^k / k.factorial) := by
    rw [Real.norm_eq_abs, show U k x = |F k x - G k x| from rfl, abs_abs, add_mul]
    exact (abs_sub _ _).trans (add_le_add (abs_curveEvolutionTerm_le M hst hF k x)
      (abs_curveEvolutionTerm_le M hst hG k x))
  have hi (k) : Integrable (U k) M.prior :=
    .of_bound (hU k).aestronglyMeasurable _ (ae_of_all _ (hbound k))
  have hsum := (Real.summable_pow_div_factorial (t-s)).mul_left (B+B)
  have hj : Integrable (fun x => ∑' k, U k x) M.prior :=
    .of_bound (Measurable.tsum hU).aestronglyMeasurable _
      (ae_of_all _ fun x => tsum_of_norm_bounded hsum.hasSum (fun k => hbound k x))
  have hs := (Real.summable_pow_div_factorial (t-s)).mul_left B
  have hpt (x) : |curveEvolution M a s t f x - curveEvolution M b s t g x| ≤
      ∑' k, U k x := by
    have h₁ : Summable (fun k => F k x) := .of_norm_bounded hs
      (fun k => abs_curveEvolutionTerm_le M hst hF k x)
    have h₂ : Summable (fun k => G k x) := .of_norm_bounded hs
      (fun k => abs_curveEvolutionTerm_le M hst hG k x)
    change |(∑' k, F k x) - ∑' k, G k x| ≤ _
    rw [← h₁.tsum_sub h₂]
    exact norm_tsum_le_tsum_norm (h₁.sub h₂).norm
  have hmaj := curve_majorant_hasSum (∫ x, |f x - g x| ∂M.prior) ((1+2*M.T)*B*δ) (t-s)
  have hl := integral_abs_curveEvolutionTerm_sub_le M ha hb hst hδ hcut hf hg hF hG
  have hu : Summable (fun k => ∫ x, U k x ∂M.prior) :=
    .of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _) hl hmaj.summable
  have hn : Summable (fun k => ∫ x, ‖U k x‖ ∂M.prior) := by
    simpa only [Real.norm_eq_abs, U, abs_abs] using hu
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hj (ae_of_all _ hpt)).trans ?_
  rw [← integral_tsum_of_summable_integral_norm hi hn]
  exact (hu.tsum_le_tsum hl hmaj.summable).trans_eq hmaj.tsum_eq

end NestedSampling
