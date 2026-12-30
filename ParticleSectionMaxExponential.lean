module

public import ParticleSectionMaxRecord
import Mathlib.MeasureTheory.Integral.Pi

/-! # Exponential estimate for one direct historical update -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Real
namespace ParticleReview.Growing
open Pool Menu

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {n k : ℕ}

private theorem exp_average (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ 1)
    {b : ℝ} (h : (∫ x, f x ∂ρ) ≤ b) :
    (∫ x, exp (f x) ∂ρ) ≤ exp (2*b) := by
  have hi : Integrable f ρ := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  calc
    _ ≤ ∫ x, 2 * f x + 1 ∂ρ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
        ((hi.const_mul _).add (integrable_const _)) (ae_of_all _ fun x => ?_)
      have ht := abs_exp_sub_one_le (hb x)
      rw [abs_of_nonneg (h0 x)] at ht
      change exp (f x) ≤ 2 * f x + 1
      linarith [le_abs_self (exp (f x)-1)]
    _ ≤ _ := by
      rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,integral_const,
        probReal_univ,one_smul]
      exact (add_le_add (mul_le_mul_of_nonneg_left h zero_le_two) le_rfl).trans (add_one_le_exp _)

theorem recordExp_zero (z : X → ℝ) (F : ℝ → X → Ω → X) (n : ℕ)
    (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ 1)
    {b : ℝ} (h : (∫ x, f x ∂ρ) ≤ b) :
    (∫ ζ, exp (recordSum z f (Slice.past z F 0 ζ)) ∂directLaw ρ μ n) ≤
      exp (2 * population n * b) := by
  simp only [recordSum,Finset.univ_eq_empty,Finset.sum_empty,add_zero,exp_sum]
  change (∫ ζ, (fun Y : Label n → X => ∏ i, exp (f (Y i))) ζ.1 ∂
    (Measure.pi fun _ : Label n => ρ).prod (Measure.infinitePi fun _ : ℕ => directEventLaw μ n)) ≤ _
  rw [integral_fun_fst (fun Y : Label n → X => ∏ i, exp (f (Y i))),
    integral_fintype_prod_eq_pow (fun x => exp (f x)),probReal_univ,one_smul]
  refine (pow_le_pow_left₀ (integral_nonneg fun x => (exp_pos (f x)).le)
    (exp_average ρ hf h0 hb h) _).trans_eq ?_
  rw [← exp_nat_mul]
  congr 1
  simp [population,Label]
  ring

theorem recordExp_step (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (n k : ℕ)
    (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ 1) :
    (∫ ζ, exp (recordSum z f (Slice.past z F (k+1) ζ)) ∂directLaw ρ μ n) ≤
      ∫ ζ, exp (recordSum z (fun x => f x + 2/(n+1:ℝ) * maxStep D Q z f x)
        (Slice.past z F k ζ)) ∂directLaw ρ μ n := by
  let P := Slice.past z F (n := n) k
  let G (t : Slice.Past X n k × DirectEvent Ω n) :=
    exp (recordSum z f t.1 + f (freshBirth z F t.1.2 t.2))
  let M := maxStep D Q z f
  let u (x : X) := f x + 2/(n+1:ℝ) * M x
  let L (t : Slice.Past X n k) := exp (recordSum z u t)
  have hm : Measurable G := (((recordSum_measurable hz hf n k).comp measurable_fst).add
    (hf.comp ((measurable_freshBirth hz hF n).comp
      (measurable_fst.snd.prodMk measurable_snd)))).exp
  have hP : Measurable P := Slice.measurable_past hz hF n k
  have hmap : Measurable (fun ζ : DirectNoise X Ω n => (P ζ,ζ.2 k)) :=
    hP.prodMk measurable_snd.eval
  let η := (directLaw ρ μ n).map P
  have : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).mpr inferInstance
  have hu : Measurable u := hf.add (measurable_const.mul (measurable_maxStep D Q hz hf))
  have hL : Measurable L := (recordSum_measurable hz hu n k).exp
  have hfb (x) := (le_abs_self _).trans (hb x)
  have hub (x) : u x ≤ 1 + 2/(n+1:ℝ)*1 :=
    add_le_add (hfb x) (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (maxStep_bound D Q hz h0 hb x)) (by positivity))
  have hi : Integrable L η := .of_bound hL.aestronglyMeasurable
    (exp ((population n+k)*(1+2/(n+1:ℝ)*1))) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (recordSum_le z hub t))
  have hj : Integrable G (η.prod (directEventLaw μ n)) := .of_bound hm.aestronglyMeasurable
    (exp ((population n+k)*1+1)) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (add_le_add (recordSum_le z hfb t.1) (hfb _)))
  simp_rw [recordSum_succ]
  change (∫ ζ, G (P ζ,ζ.2 k) ∂directLaw ρ μ n) ≤ ∫ ζ, L (P ζ) ∂directLaw ρ μ n
  rw [← integral_map hmap.aemeasurable hm.aestronglyMeasurable,
    ← integral_map hP.aemeasurable hL.aestronglyMeasurable, Slice.past_fresh ρ μ hz hF n k,
    integral_prod _ hj]
  refine integral_mono hj.integral_prod_left hi fun t => ?_
  have he := exp_average (directEventLaw μ n)
    (f := fun e => f (freshBirth z F t.2 e))
    (hf.comp (measurable_freshBirth hz hF n).of_uncurry_left)
    (fun _ => h0 _) (fun _ => hb _) (freshBirth_le μ hz hF hl t hf h0 hb)
  change (∫ e, exp (recordSum z f t + f (freshBirth z F t.2 e)) ∂directEventLaw μ n) ≤ _
  simp_rw [exp_add]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  unfold L
  congr 1
  simp only [recordSum,u,M,Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end ParticleReview.Growing
