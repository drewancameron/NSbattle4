module

public import ParticleIntrinsicSampler
import ParticleRandomRankShrinkingOrder
import ParticleMixShared
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The birth score dominates a uniform draw

For a fixed order and parent the initial score is at least the deleted
score. Each strict attempt preserves this inequality. At the last
attempt the output score therefore dominates the proposed score, whose
law is uniform for either branch. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Intrinsic
open Menu

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

private def z₀ (t : ℝ) := 1 - 1 / (1 + max 0 t)

private theorem mz : Measurable z₀ :=
  measurable_const.sub (measurable_const.div (measurable_const.add (measurable_const.max measurable_id)))

private theorem proposal_uniform (x : ℝ × Y) (p : Mix.Weight) :
    (Mix.kernel p (fun b => branches radial ν 1 b 0) x).map down = unitDraw := by
  have he : (Menu.redrawFst radial x).map down = unitDraw := by
    rw [Menu.redrawFst,Kernel.prod_apply,Kernel.const_apply,Kernel.deterministic_apply]
    exact down_map (Measure.dirac x.2)
  ext B hB
  rw [Measure.map_apply measurable_down hB,Mix.kernel_apply,Measure.add_apply,
    Measure.smul_apply,Measure.smul_apply]
  change ENNReal.ofReal (p : ℝ) * prior ν (down ⁻¹' B) +
    ENNReal.ofReal (1-(p:ℝ)) * Menu.redrawFst radial x (down ⁻¹' B) = _
  rw [← Measure.map_apply measurable_down hB,← Measure.map_apply measurable_down hB,
    down_map ν,he,← add_mul,← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2),
    add_sub_cancel,ENNReal.ofReal_one,one_mul]

private theorem last_bound {f : ℝ → ENNReal} (hf : Measurable f)
    (hdec : ∀ u v : ℝ, 0 < u → u ≤ v → f v ≤ f u)
    (p : Mix.Weight) (a : ℝ) (l : ℕ) (x : ℝ × Y) (hx : up x ≤ a) :
    (∫⁻ y, f (down y) ∂(accepted radial ν z₀ a p ^ (l+1)) x) ≤ ∫⁻ u, f u ∂unitDraw := by
  let K := accepted radial ν z₀ a p
  let Q := Mix.kernel p (fun b => branches radial ν 1 b 0)
  have hQ : IsMarkovKernel Q := Mix.markov p _ (fun b => branches_markov radial ν 1 b 0)
  let g (x y : ℝ × Y) := if z₀ y.1 < a then y else x
  have mg (x) : Measurable (g x) :=
    Measurable.ite (measurableSet_lt (mz.comp measurable_fst) measurable_const)
      measurable_id measurable_const
  have hk (x) : K x = (Q x).map (g x) := accepted_apply radial ν mz a p x
  have mf : Measurable (fun y : ℝ × Y => f (down y)) := hf.comp measurable_down
  induction l generalizing x with
  | zero =>
    rw [pow_one]
    change (∫⁻ y, f (down y) ∂K x) ≤ _
    rw [hk x,lintegral_map mf (mg x),← proposal_uniform (ν := ν) x p,
      lintegral_map hf measurable_down]
    refine lintegral_mono fun y => hdec _ _ (down_mem y).1 ?_
    unfold g
    split
    · exact le_rfl
    · rename_i h
      have hu : up y ≥ a := le_of_not_gt h
      exact (sub_le_sub_iff_left 1).mp (hx.trans hu)
  | succ l ih =>
    have := accepted_pow_markov radial ν mz a p (l+1)
    rw [Kernel.pow_add,pow_one,Kernel.lintegral_comp _ _ _ mf]
    rw [hk x,lintegral_map mf.lintegral_kernel (mg x)]
    refine le_trans (lintegral_mono (g := fun _ => ∫⁻ u, f u ∂unitDraw) ?_) (by simp)
    intro y
    apply ih
    unfold g
    split
    · exact le_of_lt ‹z₀ y.1 < a›
    · exact hx

private theorem product_bound {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {η : Measure V} [IsProbabilityMeasure η]
    {f : U × V → ENNReal} {c : ENNReal} (hf : Measurable f)
    (h : ∀ u, (∫⁻ v, f (u,v) ∂η) ≤ c) :
    (∫⁻ t, f t ∂ρ.prod η) ≤ c := by
  rw [lintegral_prod _ hf.aemeasurable]
  exact (lintegral_mono (g := fun _ => c) h).trans (by simp)

variable {m : ℕ} {hm : 0 < m} (D : Run ν up hm) (C : Selector (ℝ × Y) Mix.Weight)

/-- Stochastic domination for every fixed physical cloud and selector.
Only monotonicity on positive scores is needed. -/
theorem birth_dominates (n k : ℕ) (X : Label n → ℝ × Y) {f : ℝ → ENNReal}
    (hf : Measurable f) (hdec : ∀ u v : ℝ, 0 < u → u ≤ v → f v ≤ f u) :
    (∫⁻ b, f (down (D.mixed.targetEventBirth C k X b))
      ∂eventLaw (Plateau.witness m hm).toSamplerData n) ≤ ∫⁻ u, f u ∂unitDraw := by
  have := D.mixedJoint
  let F := D.mixed.targetEventBirth C k X
  have hF : Measurable F :=
    D.mixed.measurable_targetEventBirth C k (X := fun _ => X) measurable_const measurable_id
  have mf : Measurable (fun y : ℝ × Y => f (down y)) := hf.comp measurable_down
  refine product_bound (ρ := uniformFinite (OrderCode n))
    (η := (uniformFinite (Fin (n+1))).prod
      (Measure.pi fun _ : Fin m => (Plateau.witness m hm).toSamplerData.proposal.prod unitDraw))
    (f := fun b => f (down (F b))) (mf.comp hF) (fun o => ?_)
  refine product_bound (ρ := uniformFinite (Fin (n+1)))
    (η := Measure.pi fun _ : Fin m => (Plateau.witness m hm).toSamplerData.proposal.prod unitDraw)
    (f := fun e => f (down (F (o,e))))
    ((mf.comp hF).comp measurable_prodMk_left) (fun i => ?_)
  have hFi : Measurable (fun e : Fin m → Point 2 × ℝ => F (o,i,e)) :=
    hF.comp (measurable_const.prodMk measurable_prodMk_left)
  refine le_trans (le_of_eq (lintegral_map (μ := Measure.pi fun _ : Fin m =>
    (Plateau.witness m hm).toSamplerData.proposal.prod unitDraw) mf hFi).symm) ?_
  let v := victimRank up X o
  let p := C.c n k X o
  have hv : up (X (v.succAbove i)) ≤ up (X v) := by
    have h := (D.mixed.presentation p).rank_le_victim X o (v.succAbove i)
    rw [D.mixed.rank_eq,← D.mixed.victimRank_eq p] at h
    exact h
  have he := birth_law (z := z₀) D mz C k X o i
  refine le_trans (le_of_eq (congrArg (fun ρ : Measure (ℝ × Y) => ∫⁻ y, f (down y) ∂ρ) he)) ?_
  have hb := last_bound (ν := ν) hf hdec p (up (X v)) (m-1) _ hv
  rw [Nat.sub_add_cancel hm] at hb
  exact hb

/-- Inverse moment on the fresh event law, uniformly over the past. -/
theorem birth_inverse (n : ℕ) (hn : 16 ≤ population n) (k : ℕ) (X : Label n → ℝ × Y) :
    let P := eventLaw (Plateau.witness m hm).toSamplerData n
    (∀ᵐ b ∂P, 0 < down (D.mixed.targetEventBirth C k X b)) ∧
    Integrable (fun b => down (D.mixed.targetEventBirth C k X b) ^ (-(8 / population n))) P ∧
    (∫ b, down (D.mixed.targetEventBirth C k X b) ^ (-(8 / population n)) ∂P) ≤
      1 / (1 - 8 / population n) := by
  intro P
  have := D.mixedJoint
  let F := D.mixed.targetEventBirth C k X
  have hF : Measurable F :=
    D.mixed.measurable_targetEventBirth C k (X := fun _ => X) measurable_const measurable_id
  let g := fun t : ℝ => t ^ (-(8 / population n))
  have hg : Measurable g := by unfold g; fun_prop
  have hp : 0 < population n := by linarith
  have h8 : 8 / population n < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have he : (∫ t, g t ∂unitDraw) = 1 / (1 - 8 / population n) := by
    unfold g
    rw [unitDraw,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,integral_rpow (.inl (by linarith)),
      Real.zero_rpow (by linarith),Real.one_rpow,sub_zero,neg_add_eq_sub]
  have hpos : 0 < 1 / (1 - 8 / population n) := one_div_pos.mpr (sub_pos.mpr h8)
  have hi : Integrable g unitDraw := by
    by_contra h
    exact hpos.ne' (he.symm.trans (integral_undef h))
  have hnn : 0 ≤ᵐ[unitDraw] g :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => Real.rpow_nonneg ht.1.le _
  have hb := birth_dominates D C n k X hg.ennreal_ofReal (fun u v hu huv =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hu huv (by exact neg_nonpos.mpr (by positivity))))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,he] at hb
  have h0 : 0 ≤ᵐ[P] (fun b => g (down (F b))) :=
    ae_of_all _ fun b => Real.rpow_nonneg (down_mem _).1.le _
  have hI : Integrable (fun b => g (down (F b))) P :=
    ⟨(hg.comp (measurable_down.comp hF)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal h0).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨ae_of_all _ fun _ => (down_mem _).1,hI,?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff hpos.le).mp
    ((ofReal_integral_eq_lintegral_ofReal hI h0).trans_le hb)

end ParticleReview.Intrinsic
