module

public import ParticleWeightedBirthWalk
import all ConditionalBirth
import ParticleMixShared

/-! # The birth moments of a centred radial tail at a realised cut

Fix the labelled cloud and deletion order, then average over the uniform
parent and the native attempt block. The deleted mark is zero. Every
surviving label occurs exactly once, including repeated locations. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Intrinsic
open Menu

private theorem weighted_average {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] {n : ℕ}
    (B : Fin (n+1) × Ω → ℝ) (hb : Measurable B)
    (u : Label n → ℝ) (v : Label n) (hv : u v = 0) {s d : ℝ}
    (h : ∀ i, Integrable (fun e => B (i,e)) ρ ∧
      Integrable (fun e => B (i,e) ^ 2) ρ ∧
      (∫ e, B (i,e) ∂ρ) = s * u (v.succAbove i) ∧
      (∫ e, B (i,e) ^ 2 ∂ρ) ≤ u (v.succAbove i) ^ 2 + d) :
    let P := (uniformFinite (Fin (n+1))).prod ρ
    Integrable B P ∧ Integrable (fun e => B e ^ 2) P ∧
      (∫ e, B e ∂P) = s * (∑ i, u i) / (n+1:ℝ) ∧
      (∫ e, B e ^ 2 ∂P) ≤ (∑ i, u i ^ 2) / (n+1:ℝ) + d := by
  intro P
  have h1 : Integrable B P := (integrable_prod_iff hb.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun i => (h i).1,.of_finite⟩
  have h2 : Integrable (fun e => B e ^ 2) P :=
    (integrable_prod_iff (hb.pow_const 2).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun i => (h i).2.1,.of_finite⟩
  refine ⟨h1,h2,?_,?_⟩
  · rw [integral_prod _ h1,integral_uniform_seed,Fin.sum_univ_succAbove u v,hv,zero_add,
      Finset.mul_sum]
    exact congrArg (· / (n+1:ℝ)) (Finset.sum_congr rfl fun i _ => (h i).2.2.1)
  · rw [integral_prod _ h2,integral_uniform_seed,Fin.sum_univ_succAbove (fun i => u i ^ 2) v,
      hv,zero_pow (by decide : 2 ≠ 0),zero_add]
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (h i).2.2.2)
      (by positivity : 0 ≤ (n+1:ℝ))).trans_eq ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp

private theorem weighted_transfer {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {F : E → ℝ} {W : Ω → E} {ρ : Measure Ω} {P : Measure E} {b d : ℝ}
    (hF : Measurable F) (hW : Measurable W) (he : ρ.map W = P)
    (h : Integrable F P ∧ Integrable (fun y => F y ^ 2) P ∧
      (∫ y, F y ∂P) = b ∧ (∫ y, F y ^ 2 ∂P) ≤ d) :
    Integrable (fun e => F (W e)) ρ ∧ Integrable (fun e => F (W e) ^ 2) ρ ∧
      (∫ e, F (W e) ∂ρ) = b ∧ (∫ e, F (W e) ^ 2 ∂ρ) ≤ d := by
  rw [← he,integral_map hW.aemeasurable hF.aestronglyMeasurable,
    integral_map hW.aemeasurable (hF.pow_const 2).aestronglyMeasurable,
    integrable_map_measure hF.aestronglyMeasurable hW.aemeasurable,
    integrable_map_measure (hF.pow_const 2).aestronglyMeasurable hW.aemeasurable] at h
  exact h

private theorem tail_birth_law {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {m n : ℕ} {hm : 0 < m}
    {z : ℝ × Y → ℝ} (D : Run ν z hm) (hz : z = tailRank ∘ Prod.fst)
    (C : Selector (ℝ × Y) Mix.Weight) (k : ℕ) (X : Label n → ℝ × Y)
    (o : OrderCode n) (i : Fin (n+1)) :
    let v := victimRank z X o
    (Measure.pi fun _ : Fin m => (Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
      (fun e => D.mixed.targetEventBirth C k X (o,i,e)) =
      (accepted radial ν tailRank (z (X v)) (C.c n k X o) ^ m) (X (v.succAbove i)) := by
  subst z
  exact birth_law D measurable_tailRank C k X o i

/-- Exact conditional drift and a second-moment bound before the cut
reaches the support of the radial factor. -/
theorem weighted_birth {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {m n : ℕ} {hm : 0 < m} (D : Run ν down hm) (C : Selector (ℝ × Y) Mix.Weight)
    {f : ℝ → ℝ} {g : Y → ℝ} {c : ℝ}
    (hf : Measurable f) (hi : Integrable f radial) (h0 : (∫ t, f t ∂radial) = 0)
    (h2 : Integrable (fun t => f t ^ 2) radial)
    (hs : ∀ t, c ≤ tailRank t → f t = 0) (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1)
    (k : ℕ) (X : Label n → ℝ × Y) (o : OrderCode n)
    (ha : c ≤ down (X (victimRank down X o))) :
    let a := down (X (victimRank down X o))
    let F (x : ℝ × Y) := f x.1 * g x.2
    let B := fun e => F (D.mixed.targetEventBirth C k X (o,e))
    Integrable B (birthInputs hm n) ∧ Integrable (fun e => B e ^ 2) (birthInputs hm n) ∧
      (∫ e, B e ∂birthInputs hm n) = (1-a)^m * (∑ i, F (X i)) / (n+1:ℝ) ∧
      (∫ e, B e ^ 2 ∂birthInputs hm n) ≤ (∑ i, F (X i)^2)/(n+1:ℝ) +
        m * (∫ t, f t ^ 2 ∂radial) := by
  intro a F B
  let v := victimRank down X o
  let p := C.c n k X o
  let ρ := Measure.pi fun _ : Fin m => (Plateau.witness m hm).toSamplerData.proposal.prod unitDraw
  have := D.mixedJoint
  have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hB : Measurable B := hF.comp (D.mixed.measurable_targetEventBirth C k
    (X := fun _ => X) (b := fun e => (o,e)) measurable_const measurable_prodMk_left)
  have hv : F (X v) = 0 := by unfold F; rw [hs _ ha,zero_mul]
  refine weighted_average ρ B hB (fun i => F (X i)) v hv (fun i => ?_)
  let W := fun e : Fin m → Point 2 × ℝ => D.mixed.targetEventBirth C k X (o,i,e)
  have hW : Measurable W := D.mixed.measurable_targetEventBirth C k
    (X := fun _ => X) (b := fun e => (o,i,e)) measurable_const
    (measurable_const.prodMk measurable_prodMk_left)
  have he : ρ.map W = (accepted radial ν tailRank a p ^ m) (X (v.succAbove i)) :=
    tail_birth_law D rfl C k X o i
  have hw := weighted_walk ν hf hi h0 h2 (a := a) (fun t ht => hs t (ha.trans ht)) hg bg
    (Ioc_subset_Icc_self (down_mem (X v))) p m (X (v.succAbove i))
  exact weighted_transfer (F := F) (W := W) hF hW he hw

end ParticleReview.Intrinsic
