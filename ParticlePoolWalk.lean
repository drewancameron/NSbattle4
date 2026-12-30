module

public import ParticlePoolBranches
public import ParticlePoolFormula
import all ParticleLocationWalk

/-! # A strict mixed walk with the law of a conditional pool

The redraw law is unchanged almost surely after a redraw. Hence each
attempt contracts the expected mark towards its conditional mean on
the strict cut, with the same contraction factor throughout the walk.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Pool
open Location

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {R : Kernel X X} [IsMarkovKernel R] {z f : X → ℝ} {B : ℝ}

private theorem pass_mean (μ : Measure X) [IsProbabilityMeasure μ]
    (hz : Measurable z) (a : ℝ) (f : X → ℝ) :
    ∃ c : ℝ, (∫ y, if z y < a then f y else 0 ∂μ) = mass μ z a * c := by
  by_cases h : mass μ z a = 0
  · let b (t : X) := if z t < a then (1:ℝ) else 0
    have hs : MeasurableSet {t | z t < a} := measurableSet_lt hz measurable_const
    have hi : Integrable b μ := (integrable_const 1).indicator hs
    have hn : 0 ≤ b := by intro t; unfold b; split <;> simp
    have he := (integral_eq_zero_iff_of_nonneg hn hi).mp h
    refine ⟨0, ?_⟩
    rw [mul_zero, ← integral_zero X ℝ (μ := μ)]
    apply integral_congr_ae
    filter_upwards [he] with t ht
    by_cases ht' : z t < a <;> simp [b, ht'] at ht ⊢
  exact ⟨_, (mul_div_cancel₀ _ h).symm⟩

private theorem attempt (p : Mix.Weight) (a : ℝ) (x : X)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) :
    (∫ t, f (if z t < a then t else x) ∂Mix.kernel p (branches R) x) =
      (1 - p.val * mass (R x) z a) * f x +
        p.val * (∫ t, if z t < a then f t else 0 ∂R x) := by
  let F (t : X) := f (if z t < a then t else x)
  have hs : MeasurableSet {t | z t < a} := measurableSet_lt hz measurable_const
  have hm : Measurable F := hf.comp (Measurable.ite hs measurable_id measurable_const)
  have hi (μ : Measure X) [IsProbabilityMeasure μ] : Integrable F μ :=
    .of_bound hm.aestronglyMeasurable B (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]; exact hb _)
  let g (t : X) := if z t < a then f t else 0
  let b (t : X) := if z t < a then (1:ℝ) else 0
  have hfi : Integrable f (R x) := .of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun y => by simpa using hb y)
  have hg : Integrable g (R x) := hfi.indicator hs
  have h1 : Integrable (fun _ => (1:ℝ)) (R x) := integrable_const _
  have hbi : Integrable b (R x) := h1.indicator hs
  have hr : (∫ t, F t ∂R x) = (∫ t, g t ∂R x) + (1 - mass (R x) z a) * f x := by
    have e : F = fun t => g t + (1 - b t) * f x := by
      funext t
      by_cases h : z t < a <;> simp [F,g,b,h]
    have hd : Integrable (fun t => 1 - b t) (R x) := h1.sub hbi
    rw [e, integral_add hg (hd.mul_const _), integral_mul_const, integral_sub h1 hbi]
    simp [mass,b]
  change (∫ t, F t ∂Mix.kernel p (branches R) x) = _
  rw [Mix.kernel_apply, show branches R true = R from rfl,
    show branches R false = Kernel.id from rfl, Kernel.id_apply,
    integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
      ((hi _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal p.2.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2), integral_dirac' F x hm.stronglyMeasurable,
    hr, show F x = f x by simp [F], smul_eq_mul, smul_eq_mul]
  unfold g
  ring

private theorem run_integral {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Fin (n+1) → X → Ω → X} (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) (x : X) :
    (∫ e, f (run g x e) ∂Measure.pi fun _ => μ) =
      ∫ t, ∫ e, f (run (fun i : Fin n => g i.succ) (g 0 x t) e) ∂Measure.pi fun _ => μ ∂μ := by
  let G (u : Ω × (Fin n → Ω)) := f (run (fun i : Fin n => g i.succ) (g 0 x u.1) u.2)
  have hG : Measurable G := hf.comp ((measurable_run (fun i : Fin n => hg i.succ)).comp
    ((((hg 0).of_uncurry_left (x := x)).comp measurable_fst).prodMk measurable_snd))
  have hi : Integrable G (μ.prod (Measure.pi fun _ => μ)) :=
    .of_bound hG.aestronglyMeasurable B (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]; exact hb _)
  have split := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
  refine Eq.trans ?_ ((split.integral_comp' G).trans (integral_prod G hi))
  simp only [G,run,List.finRange_succ,List.foldl_cons,List.foldl_map,
    MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,Equiv.coe_fn_symm_mk,
    Fin.removeNth,Fin.succAbove_zero]

private theorem centered_run {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hR : ∀ x, ∀ᵐ y ∂R x, R y = R x) (p : Mix.Weight) (a : ℝ)
    (hz : Measurable z) {g : Fin n → X → Ω → X}
    (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) (x : X)
    (hl : ∀ i y, R y = R x → μ.map (g i y) =
      (Mix.kernel p (branches R) y).map (fun t => if z t < a then t else y))
    (hc : (∫ y, if z y < a then f y else 0 ∂R x) = 0) :
    (∫ e, f (run g x e) ∂Measure.pi fun _ => μ) =
      (1 - p.val * mass (R x) z a)^n * f x := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih =>
    let ν : Measure (Fin n → Ω) := Measure.pi fun _ => μ
    let v := fun i : Fin n => g i.succ
    let F (y : X) := ∫ e, f (run v y e) ∂ν
    have hm0 : Measurable (Function.uncurry (fun y e => f (run v y e))) :=
      hf.comp (measurable_run (g := v) fun i => hg i.succ)
    have hm : Measurable F := hm0.stronglyMeasurable.integral_prod_right.measurable
    have hB (y : X) : |F y| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ fun e => by
        rw [Real.norm_eq_abs]; exact hb _)).trans_eq (by simp)
    have he (y : X) (hy : R y = R x) :
        F y = (1 - p.val * mass (R x) z a)^n * f y := by
      rw [← hy]
      exact ih (fun i => hg i.succ) y (fun i t ht => hl i.succ t (ht.trans hy)) (hy.symm ▸ hc)
    have h0 : (∫ y, if z y < a then F y else 0 ∂R x) = 0 := by
      calc
        _ = ∫ y, (1 - p.val * mass (R x) z a)^n * (if z y < a then f y else 0) ∂R x := by
          apply integral_congr_ae
          filter_upwards [hR x] with y hy
          by_cases h : z y < a <;> simp [h, he y hy]
        _ = 0 := by rw [integral_const_mul, hc, mul_zero]
    have ha : Measurable (fun t => if z t < a then t else x) :=
      Measurable.ite (measurableSet_lt hz measurable_const) measurable_id measurable_const
    rw [run_integral μ hg hf hb x]
    change (∫ t, F (g 0 x t) ∂μ) = _
    rw [← integral_map (φ := g 0 x) (hg 0).of_uncurry_left.aemeasurable
      hm.aestronglyMeasurable, hl 0 x rfl, integral_map ha.aemeasurable hm.aestronglyMeasurable,
      attempt p a x hz hm hB, h0, he x rfl, pow_succ']
    ring

variable {d : ℕ} {M : Model d} {π : Measure X} {ι : Type} {K : ι → Fin M.T → Kernel X X}

/-- The strict walk may have any realization, provided all attempted
laws on the seed's fibre use the same redraw weight. -/
theorem walk_eq_op_of_law (D : Menu.Lift M π z K) (i : ι)
    (hR : ∀ x, ∀ᵐ y ∂R x, R y = R x) (p : Mix.Weight) (a : ℝ) (x : X)
    (hl : ∀ j y, R y = R x → K i j y = Mix.kernel p (branches R) y)
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ B)
    (he : (1 - p.val * mass (R x) z a)^M.T = hold M.T (mass (R x) z a)) :
    (∫ y, f y ∂(Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map
      ((D.presentation i).walk (1-a) x)) = op (R x) M.T z a f x := by
  let μ := M.toSamplerData.proposal.prod unitDraw
  let ν := Measure.pi fun _ : Fin M.T => μ
  let g := fun j => (D.presentation i).step j (1-a)
  have hz : Measurable z := D.rank_eq i ▸ (D.presentation i).measurable_rank
  have hg (j) : Measurable (Function.uncurry (g j)) :=
    (D.presentation i).measurable_step j measurable_const measurable_fst measurable_snd
  have hg' (j) (y : X) (hy : R y = R x) : μ.map (g j y) =
      (Mix.kernel p (branches R) y).map (fun t => if z t < a then t else y) := by
    let accept := fun t => if z t < a then t else y
    have ha : Measurable accept :=
      Measurable.ite (measurableSet_lt hz measurable_const) measurable_id measurable_const
    have e : g j y = accept ∘ (D.presentation i).draw j y := by
      funext u
      simp only [g,Conull.Presentation.step,Conull.Presentation.likelihood,D.rank_eq,
        sub_lt_sub_iff_left,Function.comp_apply,accept]
    unfold μ
    rw [e, ← Measure.map_map ha ((D.presentation i).measurable_draw j).of_uncurry_left,
      D.draw_law, hl j y hy]
  obtain ⟨c, hc⟩ := pass_mean (R x) hz a f
  let F (y : X) := f y - c
  have hb' (y : X) : |F y| ≤ B + |c| := (abs_sub _ _).trans (add_le_add_left (hb y) _)
  have h0 : (∫ y, if z y < a then F y else 0 ∂R x) = 0 := by
    have hs : MeasurableSet {t | z t < a} := measurableSet_lt hz measurable_const
    have hi : Integrable f (R x) := .of_bound hf.aestronglyMeasurable B
      (ae_of_all _ fun y => by simpa using hb y)
    have h1 : Integrable (fun t => if z t < a then f t else 0) (R x) := hi.indicator hs
    have h2 : Integrable (fun t => if z t < a then (1:ℝ) else 0) (R x) :=
      (integrable_const _).indicator hs
    have e (y : X) : (if z y < a then F y else 0) =
        (if z y < a then f y else 0) - (if z y < a then (1:ℝ) else 0) * c := by
      by_cases h : z y < a <;> simp [F,h]
    simp_rw [e]
    rw [integral_sub h1 (h2.mul_const _), integral_mul_const, hc]
    exact sub_self _
  have hw : Measurable (run g x) := (measurable_run hg).of_uncurry_left
  have hi : Integrable (fun e => f (run g x e)) ν :=
    .of_bound (hf.comp hw).aestronglyMeasurable B (ae_of_all _ fun e => by
      rw [Real.norm_eq_abs]; exact hb _)
  have h := centered_run μ hR p a hz hg (hf.sub measurable_const) hb' x hg' h0
  change (∫ e, f (run g x e) - c ∂ν) = _ at h
  rw [integral_sub hi (integrable_const c), integral_const, probReal_univ,
    one_smul, he] at h
  change (∫ y, f y ∂ν.map (run g x)) = _
  rw [integral_map hw.aemeasurable hf.aestronglyMeasurable, op_eq _ _ hz hf hb, hc]
  change _ - c = _ * (f x - c) at h
  linear_combination h - c * hold_add M.T (mass (R x) z a)

/-- A mixed redraw and identity lift realizing the exact conditional pool. -/
theorem walk_eq_op (D : Menu.Lift M π z (fun b _ => branches R b))
    (hR : ∀ x, ∀ᵐ y ∂R x, R y = R x) (p : Mix.Weight) (a : ℝ) (x : X)
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ B)
    (he : (1 - p.val * mass (R x) z a)^M.T = hold M.T (mass (R x) z a)) :
    (∫ y, f y ∂(Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map
      ((D.mixed.presentation p).walk (1-a) x)) = op (R x) M.T z a f x :=
  walk_eq_op_of_law D.mixed p hR p a x (fun _ _ _ => rfl) hf hb he

end ParticleReview.Pool
