module

public import ParticleGateInference

/-! # Atomlessness of the ridge fit after any one deletion

For fixed other survivors the sample variance is a nonconstant quadratic
in one coordinate as soon as two labels survive. Recovering this variance
from the fitted matrix rules out any prescribed countable set of shapes.
The exceptional event works simultaneously for every possible victim. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Gate
open Menu Mix.Covariance

private def spread (n : ℕ) (a b t : ℝ) :=
  (t^2 + b) / (n+1:ℝ) - ((t+a) / (n+1:ℝ))^2

private theorem level_finite {n : ℕ} (hn : 0 < n) (a b c : ℝ) :
    {t | spread n a b t = c}.Finite := by
  by_cases h : ∃ u, spread n a b u = c
  · obtain ⟨u,hu⟩ := h
    refine (show ({u, 2*a/n - u} : Set ℝ).Finite by simp).subset ?_
    intro t ht
    have he : spread n a b t = spread n a b u := Eq.trans ht hu.symm
    unfold spread at he
    field_simp at he
    have hz : (t-u) * ((t+u)*n - 2*a) = 0 := by linarith only [he]
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (show t = 2*a/n - u from
        eq_sub_of_add_eq ((eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr (sub_eq_zero.mp h)))
  · rw [show {t | spread n a b t = c} = ∅ from eq_empty_of_forall_notMem fun t ht => h ⟨t,ht⟩]
    exact finite_empty

variable {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
    {x : E → ℝ} {n : ℕ}

/-- The fit uses divisor n+1. All ranks and orders share the same good event. -/
theorem spread_avoids (hx : Measurable x) [NullSingletonClass (π.map x)] (hn : 0 < n)
    {S : Set ℝ} (hS : S.Countable) :
    ∀ᵐ X ∂Measure.pi (fun _ : Label n => π), ∀ (z : E → ℝ) (o : OrderCode n),
      physicalSpread z x X o ∉ S := by
  let ν := Measure.pi (fun _ : Fin n => π)
  let F (w : (Fin n → E) × E) := spread n (∑ j, x (w.1 j)) (∑ j, x (w.1 j)^2) (x w.2)
  have hm : Measurable F := by unfold F spread; fun_prop
  have hg : ∀ᵐ w ∂ν.prod π, F w ∉ S := by
    refine (Measure.ae_prod_iff_ae_ae (hm hS.measurableSet).compl).mpr (ae_of_all _ fun Y => ?_)
    let a := ∑ j, x (Y j)
    let b := ∑ j, x (Y j)^2
    have h : (spread n a b ⁻¹' S).Countable :=
      (hS.biUnion (t := fun c _ => {t | spread n a b t = c})
        (fun c _ => (level_finite hn a b c).countable)).mono fun t ht =>
          mem_iUnion.mpr ⟨spread n a b t,mem_iUnion.mpr ⟨ht,rfl⟩⟩
    exact ae_of_ae_map hx.aemeasurable
      (measure_eq_zero_iff_ae_notMem.mp (h.measure_zero (π.map x)))
  have ha (i : Label n) :
      ∀ᵐ X ∂Measure.pi (fun _ : Label n => π),
        (∑ j : Fin (n+1), x (X (i.succAbove j))^2) / (n+1:ℝ) -
          ((∑ j : Fin (n+1), x (X (i.succAbove j))) / (n+1:ℝ))^2 ∉ S := by
    have hp := Measure.measurePreserving_swap.comp
      ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => π) 0).comp
        (measurePreserving_snd.comp
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => π) i)))
    filter_upwards [hp.quasiMeasurePreserving.ae hg] with X hX
    rw [Fin.sum_univ_succAbove _ 0,Fin.sum_univ_succAbove
      (fun j => x (X (i.succAbove j))) 0]
    exact hX
  filter_upwards [ae_all_iff.mpr ha] with X hX
  exact fun z o => hX (victimRank z X o)

/-- Undo the normalization using both diagonal entries and the known ridge. -/
def recoverX (τ : ℝ) (p : Shape) := τ * (p 0 : ℝ) / (1 - ((p 0 : ℝ) + (p 1 : ℝ)))

theorem Valid.recover {m : Fin 5 → ℝ} (hm : Valid m) {τ : ℝ} (hτ : 0 < τ) :
    recoverX τ (shape hτ m) = diagX m := by
  have hd := add_pos_of_pos_of_nonneg hτ hm.trace_nonneg
  rw [recoverX,(hm.entries hτ).1,(hm.entries hτ).2.1,← add_div,
    show diagX m + diagY m = trace m from rfl,
    show 1 - trace m / (τ + trace m) = τ / (τ + trace m) by field_simp; ring]
  field_simp

theorem shape_avoids (hx : Measurable x) [NullSingletonClass (π.map x)] (y : E → ℝ)
    {τ : ℝ} (hτ : 0 < τ) (hn : 0 < n) {S : Set Shape} (hS : S.Countable) :
    ∀ᵐ X ∂Measure.pi (fun _ : Label n => π), ∀ (z : E → ℝ) (o : OrderCode n),
      shape hτ (fun j => physicalMean z (features x y j) X o) ∉ S := by
  filter_upwards [spread_avoids (π := π) hx hn (hS.image (recoverX τ))] with X hX
  intro z o h
  exact hX z o ⟨_,h,(valid_physical z x y X o).recover hτ⟩

end ParticleReview.Gate
