module

public import ParticleMenuProduct
public import ParticleMixKernel

/-! # Refreshing an auxiliary coordinate under a strict test on the first

The mixture weight and threshold stay fixed throughout the attempts.
The auxiliary coordinate changes law only when a full redraw passes.
No rank regularity or restriction on the starting seed is required. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Intrinsic

variable {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]
    (μ : Measure E) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Both branches redraw the first coordinate. Only the true branch also
redraws the second coordinate. -/
def branches (m : ℕ) (b : Bool) (_ : Fin m) : Kernel (E × Y) (E × Y) :=
  bif b then Kernel.const _ (μ.prod ν) else Menu.redrawFst μ

theorem branches_markov (m : ℕ) (b : Bool) (j : Fin m) :
    IsMarkovKernel (branches μ ν m b j) := by
  cases b <;> simp only [branches,Bool.cond_false,Bool.cond_true] <;> infer_instance

theorem branches_reversible (m : ℕ) (b : Bool) (j : Fin m) :
    (branches μ ν m b j).IsReversible (μ.prod ν) := by
  cases b
  · exact Menu.redrawFst_reversible μ ν
  · intro A B hA hB
    simp only [branches,Bool.cond_true,Kernel.const_apply,lintegral_const,
      Measure.restrict_apply_univ]
    exact mul_comm _ _

/-- Keep the entire seed on rejection, including equality at the threshold. -/
def accepted (z : E → ℝ) (a : ℝ) (p : Mix.Weight) : Kernel (E × Y) (E × Y) :=
  (Kernel.id ×ₖ Mix.kernel p (fun b => branches μ ν 1 b 0)).map
    (fun t => if z t.2.1 < a then t.2 else t.1)

variable {z : E → ℝ}

private theorem measurable_accept (hz : Measurable z) (a : ℝ) :
    Measurable (fun t : (E × Y) × (E × Y) => if z t.2.1 < a then t.2 else t.1) :=
  Measurable.ite (measurableSet_lt (hz.comp (measurable_fst.comp measurable_snd))
    measurable_const) measurable_snd measurable_fst

theorem accepted_apply (hz : Measurable z) (a : ℝ) (p : Mix.Weight) (x : E × Y) :
    accepted μ ν z a p x =
      (Mix.kernel p (fun b => branches μ ν 1 b 0) x).map
        (fun y => if z y.1 < a then y else x) := by
  have := Mix.markov p (fun b => branches μ ν 1 b 0) (fun b => branches_markov μ ν 1 b 0)
  rw [accepted,Kernel.map_apply _ (measurable_accept hz a),Kernel.prod_apply,
    Kernel.id_apply,Measure.dirac_prod,Measure.map_map (measurable_accept hz a)
      measurable_prodMk_left]
  rfl

theorem accepted_markov (hz : Measurable z) (a : ℝ) (p : Mix.Weight) :
    IsMarkovKernel (accepted μ ν z a p) := by
  have := Mix.markov p (fun b => branches μ ν 1 b 0) (fun b => branches_markov μ ν 1 b 0)
  exact Kernel.IsMarkovKernel.map _ (measurable_accept hz a)

private theorem enters (hz : Measurable z) (a : ℝ) (p : Mix.Weight) (x : E × Y)
    {B : Set Y} (hB : MeasurableSet B) (hx : x.2 ∉ B) :
    (accepted μ ν z a p x).real (Prod.snd ⁻¹' B) =
      (p : ℝ) * μ.real {w | z w < a} * ν.real B := by
  let A := {w | z w < a}
  have hA : MeasurableSet A := measurableSet_lt hz measurable_const
  have he : (fun y : E × Y => if z y.1 < a then y else x) ⁻¹' (Prod.snd ⁻¹' B) = A ×ˢ B := by
    ext y
    by_cases hy : z y.1 < a <;> simp [A,hy,hx]
  have hf : Menu.redrawFst μ x (A ×ˢ B) = 0 := by
    rw [Menu.redrawFst_apply μ x (hA.prod hB)]
    simp [show (fun w => (w,x.2)) ⁻¹' (A ×ˢ B) = ∅ by ext; simp [hx]]
  have hm : Measurable (fun y : E × Y => if z y.1 < a then y else x) :=
    Measurable.ite (measurableSet_lt (hz.comp measurable_fst) measurable_const)
      measurable_id measurable_const
  rw [accepted_apply μ ν hz,measureReal_def,Measure.map_apply hm (measurable_snd hB),he,
    Mix.kernel_apply,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  simp only [branches,Bool.cond_false,Bool.cond_true,Kernel.const_apply,hf,smul_eq_mul,mul_zero,add_zero,
    Measure.prod_prod,ENNReal.toReal_mul,ENNReal.toReal_ofReal p.2.1,measureReal_def,mul_assoc]
  rfl

private theorem one_attempt (hz : Measurable z) (a : ℝ) (p : Mix.Weight) (x : E × Y)
    {B : Set Y} (hB : MeasurableSet B) :
    (accepted μ ν z a p x).real (Prod.snd ⁻¹' B) =
      (p : ℝ) * μ.real {w | z w < a} * ν.real B +
      (1 - (p : ℝ) * μ.real {w | z w < a}) * B.indicator (fun _ => (1:ℝ)) x.2 := by
  have := accepted_markov μ ν hz a p
  by_cases hx : x.2 ∈ B
  · have he := enters μ ν hz a p x hB.compl (not_not.mpr hx)
    rw [preimage_compl,probReal_compl_eq_one_sub (measurable_snd hB),
      probReal_compl_eq_one_sub hB] at he
    rw [indicator_of_mem hx]
    linarith
  · rw [enters μ ν hz a p x hB hx,indicator_of_notMem hx,mul_zero,add_zero]

theorem accepted_pow_markov (hz : Measurable z) (a : ℝ) (p : Mix.Weight) (k : ℕ) :
    IsMarkovKernel (accepted μ ν z a p ^ k) := by
  have := accepted_markov μ ν hz a p
  induction k with
  | zero =>
    rw [pow_zero]
    exact inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel (E × Y) (E × Y)))
  | succ k ih =>
    rw [Kernel.pow_add,pow_one]
    infer_instance

/-- Exact probability of a measurable event in the second coordinate after
k attempts from an arbitrary seed, with fixed mixture weight and cut. -/
theorem accepted_snd (hz : Measurable z) (a : ℝ) (p : Mix.Weight) (k : ℕ) (x : E × Y)
    {B : Set Y} (hB : MeasurableSet B) :
    ((accepted μ ν z a p ^ k) x).real (Prod.snd ⁻¹' B) =
      ν.real B + (1 - (p : ℝ) * μ.real {w | z w < a})^k *
        (B.indicator (fun _ => (1:ℝ)) x.2 - ν.real B) := by
  let K := accepted μ ν z a p
  have : IsMarkovKernel K := accepted_markov μ ν hz a p
  let S : Set (E × Y) := Prod.snd ⁻¹' B
  have hs : MeasurableSet S := measurable_snd hB
  induction k with
  | zero =>
    rw [pow_zero,measureReal_def]
    change (Measure.dirac x S).toReal = _
    rw [Measure.dirac_apply' _ hs]
    by_cases hx : x.2 ∈ B <;> simp [S,hx]
  | succ k ih =>
    have : IsMarkovKernel (K ^ k) := accepted_pow_markov μ ν hz a p k
    let c := (p : ℝ) * μ.real {w | z w < a}
    have step (y) : (K y S).toReal =
        c * ν.real B + (1-c) * S.indicator (fun _ => (1:ℝ)) y := by
      have e : S.indicator (fun _ => (1:ℝ)) y = B.indicator (fun _ => (1:ℝ)) y.2 := by
        by_cases h : y.2 ∈ B <;> simp [S,h]
      rw [e]
      exact one_attempt μ ν hz a p y hB
    have hi : Integrable (S.indicator (fun _ => (1:ℝ))) ((K ^ k) x) :=
      (integrable_const _).indicator hs
    change ((K ^ (k+1)) x S).toReal = _
    rw [Kernel.pow_succ_apply_eq_lintegral K k x hs,← integral_toReal
      (K.measurable_coe hs).aemeasurable (ae_of_all _ fun y => measure_lt_top (K y) S)]
    simp_rw [step]
    rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
      one_smul,integral_const_mul,integral_indicator_const _ hs,smul_eq_mul,mul_one]
    change c * ν.real B + (1-c) * ((accepted μ ν z a p ^ k) x).real (Prod.snd ⁻¹' B) = _
    rw [ih,pow_succ]
    unfold c
    ring

end ParticleReview.Intrinsic
