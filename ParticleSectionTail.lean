module

public import ParticleSectionMaxIteration

/-! # Simultaneous historical record bounds for finite families -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Real Set
namespace ParticleReview.Growing
open Pool Menu

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {ρ : Measure X} [IsProbabilityMeasure ρ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {F : ℝ → X → Ω → X} {p q s : ℝ}

/-- One exponential tail for all tests and all prefixes. Nonnegativity lets
us pay for the size of the family just once, at the final event. -/
theorem historical_family_confidence (h : (ρ ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (n k : ℕ)
    {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → X → ℝ)
    (hg : ∀ i, Measurable (g i)) (h0 : ∀ i, 0 ≤ g i) (hb : ∀ i x, g i x ≤ 1)
    (hs : 0 ≤ s) (hi : ∀ i, (∫ x, g i x ∂ρ) ≤ s^p) (t : ℝ) :
    (directLaw ρ μ n).real {ζ | ∃ j ≤ k, ∃ i,
      (1+2/(n+1:ℝ)*q)^k * (2 * population n * s + log (Fintype.card ι) + t) ≤
        recordSum z (g i) (Slice.past z F j ζ)} ≤ exp (-t) := by
  let r := 2/(n+1:ℝ)
  let K := (1+r*q)^k
  have hr : 0 ≤ r := by unfold r; positivity
  have hq := hp.symm.pos
  have hK : 0 < K := by unfold K; positivity
  let b := 2 * population n * s + log (Fintype.card ι) + t
  let T (i) (ζ : DirectNoise X Ω n) := exp (recordSum z (g i) (Slice.past z F k ζ) / K)
  let E (i) := {ζ | exp b ≤ T i ζ}
  have he (i) : (directLaw ρ μ n).real (E i) ≤ exp (2 * population n * s - b) := by
    have hm : Measurable (T i) := (((recordSum_measurable hz (hg i) n k).comp
      (Slice.measurable_past hz hF n k)).div_const _).exp
    have ht : Integrable (T i) (directLaw ρ μ n) :=
      .of_bound hm.aestronglyMeasurable (exp (((population n+k)*1)/K)) (ae_of_all _ fun ζ => by
        rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr (div_le_div_of_nonneg_right (recordSum_le z (hb i) _) hK.le))
    rw [exp_sub,le_div_iff₀' (exp_pos _)]
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
      ht (exp b)).trans ?_
    let u (x) := g i x / K
    have hu : Measurable u := (hg i).div_const _
    have hn : 0 ≤ u := fun x => div_nonneg (h0 i x) hK.le
    have hb' (x) : |u x| ≤ 1/K := by
      rw [abs_of_nonneg (hn x)]
      exact div_le_div_of_nonneg_right (hb i x) hK.le
    have hB : (1+r)^k * (1/K) ≤ 1 := by
      rw [mul_one_div,div_le_one hK]
      exact pow_le_pow_left₀ (by positivity)
        (add_le_add_right (le_mul_of_one_le_right hr hp.symm.lt.le) _) _
    have hi' : (∫ x, u x ^ p ∂ρ) ≤ (s/K)^p := by
      have hg' : Integrable (g i) ρ :=
        .of_bound (hg i).aestronglyMeasurable 1 (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs,abs_of_nonneg (h0 i x)]
          exact hb i x)
      simp only [u,div_rpow (h0 i _) hK.le,div_rpow hs hK.le,integral_div]
      refine div_le_div_of_nonneg_right (le_trans ?_ (hi i)) (by positivity)
      exact integral_mono_of_nonneg (ae_of_all _ fun x => rpow_nonneg (h0 i x) _) hg'
        (ae_of_all _ fun x => rpow_le_self_of_le_one (h0 i x) (hb i x) hp.lt.le)
    have hpast (v : Slice.Past X n k) : recordSum z u v = recordSum z (g i) v / K := by
      simp only [recordSum,u,← Finset.sum_div,add_div]
    have hexp := recordExp_lp ρ μ h hp hz hF hl n k hu hn hb' hB (div_nonneg hs hK.le) hi'
    simp_rw [hpast] at hexp
    exact hexp.trans_eq (congrArg (fun y => exp (2 * population n * y))
      (mul_div_cancel₀ s hK.ne'))
  refine (measureReal_mono (s₂ := ⋃ i, E i) ?_).trans ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum fun i _ => he i).trans_eq ?_))
  · rintro ζ ⟨j,hj,i,hb'⟩
    have hmono : Monotone (fun l => recordSum z (g i) (Slice.past z F l ζ)) := by
      refine monotone_nat_of_le_succ fun l => ?_
      rw [recordSum_succ]
      exact le_add_of_nonneg_right (h0 i _)
    exact mem_iUnion.mpr ⟨i,exp_le_exp.mpr ((le_div_iff₀' hK).mpr (hb'.trans (hmono hj)))⟩
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,b]
    rw [← exp_log (show 0 < (Fintype.card ι : ℝ) by positivity), ← exp_add,log_exp]
    congr 1
    ring

end ParticleReview.Growing
