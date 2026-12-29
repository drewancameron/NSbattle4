module

public import WordOrbitDrift
public import WordSourceChaining

/-! # Exponentially likely events along the original rows

Fixed-accuracy estimates and finite intersections can be used like ordinary
eventual estimates. Outer probability permits suprema of Borel test classes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Moderate

variable {d : ℕ} {M : Model d}

abbrev Sample (M : Model d) := Σ n, Noise M.toSamplerData n

private theorem absorb {c C : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, Real.exp (-c * population n) * C ≤ Real.exp (-(c/2) * population n) := by
  have hp : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [((Real.tendsto_exp_atTop.comp
    (hp.const_mul_atTop (half_pos hc))).eventually (eventually_ge_atTop C))] with n hn
  apply (mul_le_mul_of_nonneg_left hn (Real.exp_nonneg _)).trans_eq
  simp only [Function.comp_apply, ← Real.exp_add]
  congr 1
  ring

/-- The event holds except on a set of outer probability at most exp(−cN)
for some positive c and all sufficiently large populations. -/
def exponentialRows (M : Model d) : Filter (Sample M) where
  sets := {s | ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    (runLaw M.toSamplerData n).real {ω | ⟨n,ω⟩ ∉ s} ≤ Real.exp (-c * population n)}
  univ_sets := by
    exact ⟨1,one_pos,Eventually.of_forall fun n => by simp [Real.exp_nonneg]⟩
  sets_of_superset := by
    rintro A B ⟨c,hc,hA⟩ hAB
    refine ⟨c,hc,?_⟩
    filter_upwards [hA] with n hn
    exact (measureReal_mono (fun _ h => h ∘ @hAB _)).trans hn
  inter_sets := by
    rintro A B ⟨c,hc,hA⟩ ⟨b,hb,hB⟩
    have hm := lt_min hc hb
    refine ⟨min c b/2,half_pos hm,?_⟩
    filter_upwards [hA,hB,absorb (C := 2) hm] with n hn hn' he
    let μ := runLaw M.toSamplerData n
    let U := {ω | (⟨n,ω⟩ : Sample M) ∉ A}
    let V := {ω | (⟨n,ω⟩ : Sample M) ∉ B}
    have hp : 0 ≤ population n := by unfold population; positivity
    have hd {a : ℝ} (ha : min c b ≤ a) :
        Real.exp (-a * population n) ≤ Real.exp (-min c b * population n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) hp)
    apply le_trans (b := μ.real (U ∪ V))
    · refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hw
      exact or_iff_not_imp_left.mpr fun h h' => hw ⟨not_not.mp h,h'⟩
    · rw [mul_two] at he
      exact (measureReal_union_le U V).trans ((add_le_add
        (hn.trans (hd (min_le_left ..))) (hn'.trans (hd (min_le_right ..)))).trans he)

theorem exponentialRows_of {P : Sample M → Prop} {c C : ℝ} (hc : 0 < c)
    (he : ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω | ¬ P ⟨n,ω⟩} ≤
      Real.exp (-c * population n) * C) : ∀ᶠ z in exponentialRows M, P z := by
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [he,absorb (C := C) hc] with n h h'
  exact h.trans h'

theorem exponentialRows_bound {P : Sample M → Prop}
    (h : ∀ᶠ z in exponentialRows M, P z) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ¬ P ⟨n,ω⟩} ≤ Real.exp (-c * population n) := h

theorem row_atTop (M : Model d) : Tendsto Sigma.fst (exponentialRows M) atTop := by
  refine tendsto_atTop.2 fun k => ⟨1,one_pos,?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  change (runLaw M.toSamplerData n).real {ω | ¬ k ≤ n} ≤ _
  simp [hn,Real.exp_nonneg]

theorem population_atTop (M : Model d) :
    Tendsto (fun z => population z.1) (exponentialRows M) atTop :=
  (show Tendsto population atTop atTop from
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop).comp (row_atTop M)

end ParticleReview.Moderate
