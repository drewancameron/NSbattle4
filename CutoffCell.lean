module

public import KernelComparison

/-! # Accepted mass of a parameter cell for a physical Metropolis attempt (G3.17) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- The accepted part of one proposal whose destination lies in the cell. -/
def massCellPayoff (M : Model d) (l u : ℝ) (z : Point d × Point d) : ℝ :=
  if M.mass (z.1+z.2) ∈ Ico l u then massAcceptance M 1 z.1 (z.1+z.2) else 0

private theorem measurable_massCellPayoff (M : Model d) (l u : ℝ) :
    Measurable (massCellPayoff M l u) := by
  have hy : Measurable (fun z : Point d × Point d => z.1+z.2) := measurable_fst.add measurable_snd
  have hp := M.p_smooth.continuous.measurable
  change Measurable (fun z : Point d × Point d => if M.mass (z.1+z.2) ∈ Ico l u then massAcceptance M 1 z.1 (z.1+z.2) else 0)
  simp only [massAcceptance,M.mass_lt_one,ite_true]
  exact Measurable.ite ((M.measurable_mass.comp hy) measurableSet_Ico)
    (measurable_const.min ((hp.comp hy).div (hp.comp measurable_fst))) measurable_const

private theorem massCellPayoff_mem (M : Model d) (l u : ℝ) (z : Point d × Point d) :
    massCellPayoff M l u z ∈ Icc 0 1 := by
  unfold massCellPayoff
  split_ifs
  · exact massAcceptance_mem_Icc ..
  · exact ⟨le_rfl,zero_le_one⟩

/-- Accepted probability in the half-open strip at physical seed x. -/
def massCellAcceptance (M : Model d) (l u : ℝ) (x : Point d) : ℝ :=
  ∫ e, massCellPayoff M l u (x,e) ∂M.proposal

theorem massCellAcceptance_properties (M : Model d) (l u : ℝ) :
    Measurable (massCellAcceptance M l u) ∧ ∀ x, massCellAcceptance M l u x ∈ Icc 0 1 := by
  refine ⟨((measurable_massCellPayoff M l u).stronglyMeasurable.integral_prod_right' (ν := M.proposal)).measurable, ?_⟩
  intro x
  refine ⟨integral_nonneg (fun e => (massCellPayoff_mem M l u (x,e)).1), ?_⟩
  simpa [massCellAcceptance] using integral_mono_of_nonneg (ae_of_all _ fun e => (massCellPayoff_mem M l u (x,e)).1)
    (integrable_const (μ := M.proposal) (1:ℝ)) (ae_of_all _ fun e => (massCellPayoff_mem M l u (x,e)).2)

/-- Prior balance bounds the accepted mass of the strip by its mass-coordinate width. -/
theorem integral_massCellAcceptance_le (M : Model d) {l u : ℝ} (_hl : 0 ≤ l)
    (hlu : l ≤ u) (_hu : u ≤ 1) : (∫ x, massCellAcceptance M l u x ∂M.prior) ≤ u-l := by
  let S := M.mass ⁻¹' Ico l u
  let f : Point d → ℝ := S.indicator 1
  have hS : MeasurableSet S := M.measurable_mass measurableSet_Ico
  have hf : Measurable f := measurable_one.indicator hS
  have hpos : 0 ≤ f := indicator_nonneg (fun _ _ => zero_le_one)
  have hB (x) : |f x| ≤ 1 := by by_cases hx : x ∈ S <;> simp [f,hx]
  have hs := massCellAcceptance_properties M l u
  have he (x) : massCellAcceptance M l u x ≤ attemptTest M 1 f x := by
    rw [attemptTest_eq_integral]
    apply integral_mono_of_nonneg (ae_of_all _ fun e => (massCellPayoff_mem M l u (x,e)).1)
      (Integrable.of_bound ((measurable_attemptPayoff M 1 hf).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable _ (ae_of_all _ fun e => abs_attemptPayoff_le M 1 hB (x,e)))
    apply ae_of_all
    intro e
    have hh := mul_nonneg (sub_nonneg.mpr (massAcceptance_mem_Icc M 1 x (x+e)).2) (hpos x)
    have hc : massCellPayoff M l u (x,e) = massAcceptance M 1 x (x+e) * f (x+e) := by
      by_cases hy : x+e ∈ S <;> simp [massCellPayoff,f,S] at hy ⊢ <;> simp_all
    change massCellPayoff M l u (x,e) ≤ _ + _
    rw [hc]
    exact le_add_of_nonneg_right hh
  have hcut := integral_attemptTest_restrict M 1 hf hB
  rw [show {x | M.mass x < 1} = univ from eq_univ_of_forall M.mass_lt_one, Measure.restrict_univ] at hcut
  apply (integral_mono_of_nonneg (ae_of_all _ fun x => (hs.2 x).1)
    (.of_bound (measurable_attemptTest M 1 hf).aestronglyMeasurable _ (ae_of_all _ (abs_attemptTest_le M 1 hB))) (ae_of_all _ he)).trans
  rw [hcut,show (∫ x, f x ∂M.prior) = M.prior.real S from integral_indicator_one hS]
  change M.prior.real (M.mass ⁻¹' Ico l u) ≤ u-l
  rw [← map_measureReal_apply M.measurable_mass measurableSet_Ico, M.map_mass, measureReal_restrict_apply measurableSet_Ico]
  apply (measureReal_mono inter_subset_left (by simp)).trans
  simp [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hlu)]

/-- The same cell controls any two cutoff values in it at every physical seed. -/
theorem abs_attemptTest_sub_le_massCellAcceptance (M : Model d) {l u a b : ℝ}
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : Point d) :
    |attemptTest M a f x - attemptTest M b f x| ≤ 2*C*massCellAcceptance M l u x := by
  have hI (v : ℝ) : Integrable (fun e => attemptPayoff M v f (x,e)) M.proposal :=
    .of_bound ((measurable_attemptPayoff M v hf).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      C (ae_of_all _ fun e => abs_attemptPayoff_le M v hC (x,e))
  have hJ : Integrable (fun e => massCellPayoff M l u (x,e)) M.proposal := .of_bound
    ((measurable_massCellPayoff M l u).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (ae_of_all _ fun e => (abs_of_nonneg (massCellPayoff_mem M l u (x,e)).1).trans_le (massCellPayoff_mem M l u (x,e)).2)
  rw [attemptTest_eq_integral,attemptTest_eq_integral,← integral_sub (hI a) (hI b),massCellAcceptance,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ((hI a).sub (hI b)).norm (hJ.const_mul _) fun e => ?_)
  have hd : |f (x+e) - f x| ≤ 2*C := (abs_sub _ _).trans (by linarith [hC (x+e),hC x])
  have he : attemptPayoff M a f (x,e) - attemptPayoff M b f (x,e) =
      (massAcceptance M a x (x+e)-massAcceptance M b x (x+e))*(f (x+e)-f x) := by
    dsimp [attemptPayoff]; ring
  change |attemptPayoff M a f (x,e) - attemptPayoff M b f (x,e)| ≤ 2*C*massCellPayoff M l u (x,e)
  rw [he,abs_mul,mul_comm (2*C)]
  apply mul_le_mul _ hd (abs_nonneg _) (massCellPayoff_mem M l u (x,e)).1
  have hα := (massAcceptance_mem_Icc M 1 x (x+e)).1
  simp only [massAcceptance,M.mass_lt_one,ite_true] at hα
  by_cases h₁ : M.mass (x+e) < a <;> by_cases h₂ : M.mass (x+e) < b
  · simpa [massAcceptance,h₁,h₂] using (massCellPayoff_mem M l u (x,e)).1
  · have hB : M.mass (x+e) ∈ Ico l u := ⟨hb.1.trans (le_of_not_gt h₂),h₁.trans_le ha.2⟩
    simp [massAcceptance,h₁,h₂,massCellPayoff,hB,M.mass_lt_one,abs_of_nonneg hα]
  · have hB : M.mass (x+e) ∈ Ico l u := ⟨ha.1.trans (le_of_not_gt h₁),h₂.trans_le hb.2⟩
    simp [massAcceptance,h₁,h₂,massCellPayoff,hB,M.mass_lt_one,abs_of_nonneg hα]
  · simpa [massAcceptance,h₁,h₂] using (massCellPayoff_mem M l u (x,e)).1

end NestedSampling
