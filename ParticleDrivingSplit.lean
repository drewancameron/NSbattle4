module

public import ParticleRowL2

/-! # The covariance of arbitrary deterministic scheduled driving tests

The two mixed initial/birth terms vanish exactly on each row. This leaves
the prior covariance and the product of the two completed innovation sums. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H t u : ℝ}
  {f g : Point d → ℝ} {U V : ℝ → Point d → ℝ}

def birthSum (t : ℝ) (U : ℝ → Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (∑ k ∈ Finset.range (completed n t), S.birthInnovation n k
    (U (((k+1:ℕ) : ℝ) / population n)) ω) / Real.sqrt (population n)

def initialTerm (M : Model d) (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * (liveMean M.toSamplerData n ω 0 f - ∫ x, f x ∂M.prior)

theorem curve_on_event (ht : t ∈ Icc 0 H) (hU : RegularCurve H U)
    (n k : ℕ) (hk : k ∈ Finset.range (completed n t)) :
    let A := U (((k+1:ℕ) : ℝ) / population n)
    Measurable A ∧ ∃ B : ℝ, ∀ x, |A x| ≤ B := by
  have hN : 0 < population n := by unfold population; positivity
  have hgrid : ((k+1 : ℕ) : ℝ) / population n ∈ Icc 0 H := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, ((div_le_iff₀ hN).mpr ?_).trans ht.2⟩
    rw [mul_comm]
    exact (show ((k+1 : ℕ) : ℝ) ≤ completed n t by exact_mod_cast Finset.mem_range.mp hk).trans
      (Nat.floor_le (mul_nonneg hN.le ht.1))
  obtain ⟨B,bU⟩ := hU.2.1
  exact ⟨hU.1 _ hgrid, B, bU _ hgrid⟩

private theorem initial_at_zero (ht : t ∈ Icc 0 H) (hU : RegularCurve H U) :
    Measurable (U 0) ∧ ∃ B : ℝ, ∀ x, |U 0 x| ≤ B := by
  have h0 : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl, ht.1.trans ht.2⟩
  obtain ⟨B,bU⟩ := hU.2.1
  exact ⟨hU.1 _ h0, B, bU _ h0⟩

private theorem initial_bound (n : ℕ) {C : ℝ} (bf : ∀ x, |f x| ≤ C)
    (X : Label n → Point d) : |(∑ i, f (X i)) / population n| ≤ C := by
  have hN : 0 < population n := by unfold population; positivity
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => bf (X i))).trans_eq ?_)
  simp [Label, population, nsmul_eq_mul, mul_comm]

private theorem initial_memLp (M : Model d) (hf : Measurable f)
    {C : ℝ} (bf : ∀ x, |f x| ≤ C) (n : ℕ) :
    MemLp (fun ω => liveMean M.toSamplerData n ω 0 f) 2 (runLaw M.toSamplerData n) :=
  .of_bound (measurable_liveMean M.toSamplerData n 0 hf).aestronglyMeasurable C
    (ae_of_all _ fun ω => initial_bound n bf ω.1)

theorem initialTerm_memLp (M : Model d) (hf : Measurable f)
    {C : ℝ} (bf : ∀ x, |f x| ≤ C) (n : ℕ) :
    MemLp (initialTerm M f n) 2 (runLaw M.toSamplerData n) :=
  ((initial_memLp M hf bf n).sub (memLp_const _)).const_mul _

theorem birthSum_memLp (ht : t ∈ Icc 0 H) (hU : RegularCurve H U) (n : ℕ) :
    MemLp (birthSum S t U n) 2 (runLaw M.toSamplerData n) := by
  unfold birthSum
  simp only [div_eq_mul_inv]
  apply MemLp.mul_const
  apply memLp_finsetSum
  intro k hk
  obtain ⟨hm,B,b⟩ := curve_on_event ht hU n k hk
  exact .of_bound (S.integrable_birthInnovation n k _ hm ⟨B,b⟩).aestronglyMeasurable _
    (ae_of_all _ (S.abs_birthInnovation_le n k _ b))

theorem driving_memLp (ht : t ∈ Icc 0 H) (hU : RegularCurve H U) (n : ℕ) :
    MemLp (S.generalDrivingNoise t (U 0) U n) 2 (runLaw M.toSamplerData n) := by
  obtain ⟨hf,_,bf⟩ := initial_at_zero ht hU
  exact (initialTerm_memLp M hf bf n).add (birthSum_memLp S ht hU n)

private theorem integral_initial_live (M : Model d) (hf : Measurable f)
    {C : ℝ} (bf : ∀ x, |f x| ≤ C) (n : ℕ) :
    (∫ ω, liveMean M.toSamplerData n ω 0 f ∂runLaw M.toSamplerData n) = ∫ x, f x ∂M.prior := by
  simpa [recordMean] using integral_recordMean_zero M n hf bf

theorem initialTerm_mean (M : Model d) (hf : Measurable f)
    {C : ℝ} (bf : ∀ x, |f x| ≤ C) (n : ℕ) :
    (∫ ω, initialTerm M f n ω ∂runLaw M.toSamplerData n) = 0 := by
  unfold initialTerm
  rw [integral_const_mul, integral_sub ((initial_memLp M hf bf n).integrable (by norm_num))
    (integrable_const _), integral_initial_live M hf bf]
  simp

/-- Every bounded statistic of the initialization is orthogonal to the
innovation sum at an arbitrary deterministic horizon. -/
theorem birthSum_orthogonal (ht : t ∈ Icc 0 H) (hU : RegularCurve H U) (n : ℕ)
    {h : (Label n → Point d) → ℝ} (hh : Measurable h) {C : ℝ} (bh : ∀ x, |h x| ≤ C) :
    (∫ ω : Noise M.toSamplerData n, h ω.1 * birthSum S t U n ω ∂runLaw M.toSamplerData n) = 0 := by
  simp only [birthSum, ← mul_div_assoc, Finset.mul_sum]
  rw [integral_div, integral_finsetSum]
  · rw [Finset.sum_eq_zero, zero_div]
    intro k hk
    obtain ⟨hm,b⟩ := curve_on_event ht hU n k hk
    exact S.integral_initial_mul_birthInnovation n k hh bh hm b
  · intro k hk
    obtain ⟨hm,b⟩ := curve_on_event ht hU n k hk
    exact (S.integrable_birthInnovation n k _ hm b).bdd_mul
      (hh.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun ω => bh ω.1)

theorem driving_mean (ht : t ∈ Icc 0 H) (hU : RegularCurve H U) (n : ℕ) :
    (∫ ω, S.generalDrivingNoise t (U 0) U n ω ∂runLaw M.toSamplerData n) = 0 := by
  obtain ⟨hf,_,bf⟩ := initial_at_zero ht hU
  change (∫ ω, initialTerm M (U 0) n ω + birthSum S t U n ω ∂runLaw M.toSamplerData n) = 0
  rw [integral_add ((initialTerm_memLp M hf bf n).integrable (by norm_num))
    ((birthSum_memLp S ht hU n).integrable (by norm_num)), initialTerm_mean M hf bf, zero_add]
  simpa using birthSum_orthogonal S ht hU n (measurable_const (a := (1:ℝ))) (fun _ => le_rfl)

theorem initialTerm_birthSum (hf : Measurable f) {C : ℝ} (bf : ∀ x, |f x| ≤ C)
    (ht : t ∈ Icc 0 H) (hU : RegularCurve H U) (n : ℕ) :
    (∫ ω, initialTerm M f n ω * birthSum S t U n ω ∂runLaw M.toSamplerData n) = 0 := by
  let m := ∫ x, f x ∂M.prior
  let L (X : Label n → Point d) := (∑ i, f (X i)) / population n - m
  have hm : Measurable L :=
    ((Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).div_const _).sub_const _
  have hb (X) : |L X| ≤ C + |m| :=
    (abs_sub _ _).trans (add_le_add_left (initial_bound n bf X) _)
  change (∫ ω : Noise M.toSamplerData n, Real.sqrt (population n) * L ω.1 *
    birthSum S t U n ω ∂runLaw M.toSamplerData n) = 0
  simp only [mul_assoc, integral_const_mul, birthSum_orthogonal S ht hU n hm hb, mul_zero]

theorem initialTerm_product (M : Model d) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) (n : ℕ) :
    (∫ ω, initialTerm M f n ω * initialTerm M g n ω ∂runLaw M.toSamplerData n) =
      testCov (fun w => ∫ x, w x ∂M.prior) f g := by
  have hf₂ : MemLp f 2 M.prior := .of_bound hf.aestronglyMeasurable C (ae_of_all _ bf)
  have hg₂ : MemLp g 2 M.prior := .of_bound hg.aestronglyMeasurable D (ae_of_all _ bg)
  have hN : 0 < population n := by unfold population; positivity
  have h := covariance_initial_liveMean M.toSamplerData n hf₂ hg₂
  rw [covariance, integral_initial_live M hf bf, integral_initial_live M hg bg,
    covariance_eq_sub hf₂ hg₂] at h
  simp only [initialTerm, mul_mul_mul_comm (Real.sqrt (population n)) _ (Real.sqrt (population n)),
    Real.mul_self_sqrt hN.le, integral_const_mul, h, mul_div_cancel₀ _ hN.ne']
  rfl

/-- The exact mixed second moment separates the prior covariance from the
remaining term even at distinct terminal times. -/
theorem driving_split (ht : t ∈ Icc 0 H) (hu : u ∈ Icc 0 H)
    (hU : RegularCurve H U) (hV : RegularCurve H V) (n : ℕ) :
    (∫ ω, S.generalDrivingNoise t (U 0) U n ω * S.generalDrivingNoise u (V 0) V n ω
        ∂runLaw M.toSamplerData n) =
      testCov (fun w => ∫ x, w x ∂M.prior) (U 0) (V 0) +
        ∫ ω, birthSum S t U n ω * birthSum S u V n ω ∂runLaw M.toSamplerData n := by
  obtain ⟨hf,_,bf⟩ := initial_at_zero ht hU
  obtain ⟨hg,_,bg⟩ := initial_at_zero hu hV
  have hI := initialTerm_memLp M hf bf n
  have hJ := initialTerm_memLp M hg bg n
  have hX := birthSum_memLp S ht hU n
  have hY := birthSum_memLp S hu hV n
  change (∫ ω, (initialTerm M (U 0) n ω + birthSum S t U n ω) *
      (initialTerm M (V 0) n ω + birthSum S u V n ω) ∂runLaw M.toSamplerData n) = _
  simp only [add_mul, mul_add, mul_comm (birthSum S t U n _) (initialTerm M (V 0) n _)]
  erw [integral_add ((hI.integrable_mul hJ).add (hJ.integrable_mul hX))
      ((hI.integrable_mul hY).add (hX.integrable_mul hY)),
    integral_add (hI.integrable_mul hJ) (hJ.integrable_mul hX),
    integral_add (hI.integrable_mul hY) (hX.integrable_mul hY)]
  simp only [Pi.mul_apply]
  rw [initialTerm_birthSum S hf bf hu hV, initialTerm_birthSum S hg bg ht hU,
    initialTerm_product M hf hg bf bg, add_zero, zero_add]

end ParticleReview
