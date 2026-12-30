module

public import ParticleMenuNative
import all ParticlePlateauSequence
import Mathlib.MeasureTheory.Integral.Prod

/-! # A maximal inequality up to exit for a process driven by fresh blocks

Freeze the cloud at the first bad state or energy crossing. The one-step
bound is required only in the good region. The first state and the state
immediately after the last allowed transition both count. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling.RankPresentation
namespace ParticleReview.Intrinsic

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
    {E : A → ℝ} {q : ℝ}

private theorem energy_step (hE : Measurable E) (h0 : ∀ x, 0 ≤ E x)
    (k : ℕ) {X : A × (ℕ → B) → A} (hm : Measurable X)
    (hp : ∀ x y, x.1 = y.1 → (∀ j < k, x.2 j = y.2 j) → X x = X y)
    (F : A × B → A) (hf : Measurable F)
    (h : ∀ x, Integrable (fun b => E (F (x,b))) ν ∧ (∫ b, E (F (x,b)) ∂ν) ≤ q * E x) :
    let P := μ.prod (Measure.infinitePi fun _ : ℕ => ν)
    Integrable (fun ω => E (X ω)) P →
      Integrable (fun ω => E (F (X ω, ω.2 k))) P ∧
      (∫ ω, E (F (X ω, ω.2 k)) ∂P) ≤ q * (∫ ω, E (X ω) ∂P) := by
  intro P hi
  let : Inhabited B := ⟨Classical.choice (nonempty_of_isProbabilityMeasure ν)⟩
  let Q := P.map X
  let v := fun ω : A × (ℕ → B) => (X ω, ω.2 k)
  have hv : Measurable v := hm.prodMk measurable_snd.eval
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he : P.map v = Q.prod ν := past_map μ ν k hm hp
  have h1 : Integrable E Q := (integrable_map_measure hE.aestronglyMeasurable hm.aemeasurable).mpr hi
  have h2 := hE.comp hf
  have h3 : Integrable (E ∘ F) (Q.prod ν) := by
    refine (integrable_prod_iff h2.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (h x).1,?_⟩
    refine (h1.const_mul q).mono' h2.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hpos : 0 ≤ ∫ b, E (F (x,b)) ∂ν := integral_nonneg fun _ => h0 _
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (h0 _), abs_of_nonneg hpos]
    exact (h x).2
  have h4 : Integrable (E ∘ F) (P.map v) := he.symm ▸ h3
  refine ⟨h4.comp_measurable hv,?_⟩
  change (∫ ω, (E ∘ F) (v ω) ∂P) ≤ _
  rw [← integral_map hv.aemeasurable h2.aestronglyMeasurable, he, integral_prod _ h3]
  refine (integral_mono h3.integral_prod_left (h1.const_mul q) (fun x => (h x).2)).trans_eq ?_
  rw [integral_const_mul, integral_map hm.aemeasurable hE.aestronglyMeasurable]

private def evolve (F : ℕ → A × B → A) (ω : A × (ℕ → B)) : ℕ → A
  | 0 => ω.1
  | k+1 => F k (evolve F ω k,ω.2 k)

private theorem evolve_mean (hE : Measurable E) (h0 : ∀ x, 0 ≤ E x) (hi : Integrable E μ)
    (hq : 1 ≤ q) (F : ℕ → A × B → A) (hf : ∀ k, Measurable (F k))
    (h : ∀ k x, Integrable (fun b => E (F k (x,b))) ν ∧ (∫ b, E (F k (x,b)) ∂ν) ≤ q * E x)
    (k : ℕ) :
    let P := μ.prod (Measure.infinitePi fun _ : ℕ => ν)
    Integrable (fun ω => E (evolve F ω k)) P ∧
    (∫ ω, E (evolve F ω k) ∂P) ≤ q^k * (∫ x, E x ∂μ) := by
  intro P
  induction k with
  | zero =>
    refine ⟨hi.comp_fst _,?_⟩
    simp only [evolve, P, integral_fun_fst E, probReal_univ, one_smul, pow_zero, one_mul, le_refl]
  | succ k ih =>
    have hm (j) : Measurable (fun ω => evolve F ω j) := by
      induction j with
      | zero => exact measurable_fst
      | succ j hj => exact (hf j).comp (hj.prodMk measurable_snd.eval)
    have hp (j) (x y : A × (ℕ → B)) (hxy : x.1 = y.1)
        (he : ∀ i < j, x.2 i = y.2 i) : evolve F x j = evolve F y j := by
      induction j with
      | zero => exact hxy
      | succ j hj => rw [evolve,evolve,hj (fun i hi => he i (by omega)),he j (by omega)]
    obtain ⟨hi',hb⟩ := energy_step μ ν hE h0 k (hm k) (hp k) (F k) (hf k) (h k) ih.1
    rw [pow_succ', mul_assoc]
    exact ⟨hi',hb.trans (mul_le_mul_of_nonneg_left ih.2 (zero_le_one.trans hq))⟩

theorem energy_max (hE : Measurable E) (h0 : ∀ x, 0 ≤ E x) (hi : Integrable E μ)
    (hq : 1 ≤ q) (F : ℕ → A × B → A) (hf : ∀ k, Measurable (F k))
    {G : Set A} (hg : MeasurableSet G)
    (h : ∀ k x, x ∈ G → Integrable (fun b => E (F k (x,b))) ν ∧
      (∫ b, E (F k (x,b)) ∂ν) ≤ q * E x)
    (X : A × (ℕ → B) → ℕ → A) (hx : ∀ ω, X ω 0 = ω.1)
    (hs : ∀ ω k, X ω (k+1) = F k (X ω k,ω.2 k)) {T : ℝ} (ht : 0 < T) (l : ℕ) :
    let P := μ.prod (Measure.infinitePi fun _ : ℕ => ν)
    P.real {ω | ∃ k ≤ l, (∀ j < k, X ω j ∈ G) ∧ T ≤ E (X ω k)} * T ≤
      q^l * (∫ x, E x ∂μ) := by
  classical
  intro P
  let Z := G ∩ {x | E x < T}
  have hz : MeasurableSet Z := hg.inter (measurableSet_lt hE measurable_const)
  let R (k : ℕ) (p : A × B) := if p.1 ∈ Z then F k p else p.1
  have hm (k) : Measurable (R k) := Measurable.ite (measurable_fst hz) (hf k) measurable_fst
  have hb (k x) : Integrable (fun b => E (R k (x,b))) ν ∧ (∫ b, E (R k (x,b)) ∂ν) ≤ q * E x := by
    by_cases ha : x ∈ Z
    · simpa only [R,ite_eq_left ha] using h k x ha.1
    simp only [R,ite_eq_right ha,integral_const,probReal_univ,one_smul]
    exact ⟨integrable_const _, le_mul_of_one_le_left (h0 x) hq⟩
  obtain ⟨hi',hb'⟩ := evolve_mean μ ν hE h0 hi hq R hm hb l
  have he (ω : A × (ℕ → B)) (k : ℕ) (ha : ∀ j < k, X ω j ∈ G) :
      T ≤ E (evolve R ω k) ∨ evolve R ω k = X ω k := by
    induction k with
    | zero => exact .inr (hx ω).symm
    | succ k ih =>
      rw [evolve]
      by_cases hh : T ≤ E (evolve R ω k)
      · have hn : evolve R ω k ∉ Z := fun hz => hh.not_gt hz.2
        simp only [R,ite_eq_right hn]
        exact .inl hh
      have hx' := (ih (fun j hj => ha j (by omega))).resolve_left hh
      have hy : evolve R ω k ∈ Z := ⟨hx'.symm ▸ ha k (by omega),lt_of_not_ge hh⟩
      simp only [R,ite_eq_left hy]
      rw [hx',hs]
      exact .inr rfl
  have sub : {ω | ∃ k ≤ l, (∀ j < k, X ω j ∈ G) ∧ T ≤ E (X ω k)} ⊆
      {ω | T ≤ E (evolve R ω l)} := by
    rintro ω ⟨k,hk,ha,ht'⟩
    have hk' : T ≤ E (evolve R ω k) := (he ω k ha).elim id (fun e => e.symm ▸ ht')
    change T ≤ E (evolve R ω l)
    clear hi' hb'
    induction l, hk using Nat.le_induction with
    | base => exact hk'
    | succ l _ ih =>
      have hn : evolve R ω l ∉ Z := fun hz => ih.not_gt hz.2
      simpa only [evolve, R,ite_eq_right hn] using ih
  refine (mul_le_mul_of_nonneg_right (measureReal_mono sub) ht.le).trans ?_
  rw [mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => h0 _) hi' T).trans hb'

end ParticleReview.Intrinsic
