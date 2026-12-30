module

public import ParticleMenuNative
import all ParticlePlateauSequence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! # Products along the labelled target history

The running product and live cloud just before a birth depend only on
the initial labels and earlier blocks. Splitting off the fresh event
therefore lets a uniform one-birth mean bound iterate without assuming
that the successive births are independent.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
open NestedSampling.RankPresentation (past_map)

namespace ParticleReview.Menu.Lift

private theorem fresh_factor {A B T : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace T] (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B)
    [IsProbabilityMeasure ν] (k : ℕ) (u : A × (ℕ → B) → ℝ × T) (hu : Measurable u)
    (hp : ∀ x y, x.1 = y.1 → (∀ j < k, x.2 j = y.2 j) → u x = u y)
    (g : T → B → ℝ) (hg : Measurable (Function.uncurry g)) (hg0 : ∀ t b, 0 ≤ g t b)
    {c : ℝ} (hb : ∀ t, Integrable (g t) ν ∧ (∫ b, g t b ∂ν) ≤ c) :
    let P := μ.prod (Measure.infinitePi fun _ : ℕ => ν)
    Integrable (fun x => (u x).1) P →
    Integrable (fun x => |(u x).1| * g (u x).2 (x.2 k)) P ∧
      (∫ x, |(u x).1| * g (u x).2 (x.2 k) ∂P) ≤ (∫ x, |(u x).1| ∂P) * c := by
  intro P hi
  let : Inhabited B := ⟨Classical.choice (nonempty_of_isProbabilityMeasure ν)⟩
  let Q := P.map u
  let v := fun x : A × (ℕ → B) => (u x,x.2 k)
  let F := fun y : (ℝ × T) × B => |y.1.1| * g y.1.2 y.2
  have hv : Measurable v := hu.prodMk measurable_snd.eval
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  have he : P.map v = Q.prod ν := past_map μ ν k hu hp
  have hF : Measurable F := (continuous_abs.measurable.comp measurable_fst.fst).mul
    (hg.comp (measurable_fst.snd.prodMk measurable_snd))
  have h0 (y) : 0 ≤ F y := mul_nonneg (abs_nonneg _) (hg0 _ _)
  have h1 : Integrable (fun p : ℝ × T => |p.1|) Q :=
    (integrable_map_measure (continuous_abs.measurable.comp measurable_fst).aestronglyMeasurable
      hu.aemeasurable).mpr hi.abs
  have h2 (p : ℝ × T) : (∫ b, F (p,b) ∂ν) ≤ |p.1| * c := by
    dsimp only [F]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb p.2).2 (abs_nonneg _)
  have h3 : Integrable F (Q.prod ν) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun p => (hb p.2).1.const_mul |p.1|,?_⟩
    refine (h1.mul_const c).mono' hF.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    have hpos : 0 ≤ ∫ b, F (p,b) ∂ν := integral_nonneg fun b => h0 (p,b)
    simp only [Real.norm_eq_abs,abs_of_nonneg (h0 _),abs_of_nonneg hpos]
    exact h2 p
  have h4 : Integrable F (P.map v) := he.symm ▸ h3
  refine ⟨h4.comp_measurable hv,?_⟩
  change (∫ x, F (v x) ∂P) ≤ _
  rw [← integral_map hv.aemeasurable hF.aestronglyMeasurable,he,integral_prod _ h3]
  refine (integral_mono h3.integral_prod_left (h1.mul_const c) h2).trans_eq ?_
  rw [integral_mul_const]
  exact congrArg (· * c) (integral_map hu.aemeasurable
    (f := fun p : ℝ × T => |p.1|) (continuous_abs.measurable.comp measurable_fst).aestronglyMeasurable)

variable {d : ℕ} {E : Type*} [MeasurableSpace E] {ι : Type} [MeasurableSpace ι]
    {M : Model d} {π : Measure E} [IsProbabilityMeasure π] {z f : E → ℝ}
    {K : ι → Fin M.T → Kernel E E} (D : Lift M π z K) [D.Joint] (C : Selector E ι) {c : ℝ}

theorem history_product (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hi : Integrable f π) (hc : 0 ≤ c) (hmean : (∫ x, f x ∂π) ≤ c) (n : ℕ)
    (hbirth : ∀ (k : ℕ) (X : Label n → E),
      Integrable (fun b => f (D.targetEventBirth C k X b)) (eventLaw M.toSamplerData n) ∧
      (∫ b, f (D.targetEventBirth C k X b) ∂eventLaw M.toSamplerData n) ≤ c) (l : ℕ) :
    let G := fun ζ : TargetNoise M E n => (∏ i, f (ζ.1 i)) *
      ∏ i ∈ Finset.range l, f (D.targetBirth C n ζ (i+1))
    Integrable G (targetLaw M π n) ∧ (∫ ζ, G ζ ∂targetLaw M π n) ≤ c^(n+2) * c^l := by
  induction l with
  | zero =>
    simp only [Finset.range_zero,Finset.prod_empty,mul_one,pow_zero,targetLaw]
    have hi' : Integrable (fun x : Label n → E => ∏ i, f (x i))
        (Measure.pi fun _ : Label n => π) := Integrable.fintype_prod (f := fun _ => f) fun _ => hi
    refine ⟨hi'.comp_fst _,?_⟩
    rw [integral_fun_fst (fun x : Label n → E => ∏ i, f (x i)),probReal_univ,
      one_smul,integral_fintype_prod_eq_pow f,Fintype.card_fin]
    exact pow_le_pow_left₀ (integral_nonneg h0) hmean _
  | succ k ih =>
    let G (ζ : TargetNoise M E n) := (∏ i, f (ζ.1 i)) *
      ∏ i ∈ Finset.range k, f (D.targetBirth C n ζ (i+1))
    let u (ζ : TargetNoise M E n) := (G ζ,D.targetLive C n ζ k)
    have hm : Measurable G := by
      have h (i : ℕ) : Measurable (fun ζ => D.targetBirth C n ζ (i+1)) :=
        D.measurable_targetBirth C n (i+1)
      unfold G
      fun_prop
    have hp : ∀ x y, x.1 = y.1 → (∀ j < k, x.2 j = y.2 j) → u x = u y := by
      intro x y hxy he
      have hl (j : ℕ) (hj : j ≤ k) : D.targetLive C n x j = D.targetLive C n y j := by
        induction j with
        | zero => exact hxy
        | succ j ih' => simp only [targetLive,ih' (by omega),he j hj]
      refine Prod.ext ?_ (hl k le_rfl)
      change G x = G y
      unfold G
      rw [hxy]
      apply congrArg (_ * ·)
      refine Finset.prod_congr rfl fun i hi' => ?_
      have hi'' := Finset.mem_range.mp hi'
      simp only [targetBirth,Nat.add_sub_cancel,hl i hi''.le,he i hi'']
    have h := fresh_factor (Measure.pi fun _ : Label n => π) (eventLaw M.toSamplerData n) k u
      (hm.prodMk (D.measurable_targetLive C n k)) hp (fun X b => f (D.targetEventBirth C k X b))
      (hf.comp (D.measurable_targetEventBirth C k measurable_fst measurable_snd))
      (fun _ _ => h0 _) (hbirth k) ih.1
    have hG (ζ) : |(u ζ).1| = G ζ := abs_of_nonneg
      (mul_nonneg (Finset.prod_nonneg fun _ _ => h0 _) (Finset.prod_nonneg fun _ _ => h0 _))
    simp only [hG] at h
    simp only [Finset.prod_range_succ,← mul_assoc,pow_succ]
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right ih.2 hc)⟩

end ParticleReview.Menu.Lift
