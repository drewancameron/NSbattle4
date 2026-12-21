module

public import ParticleG3Slot
import all ParticleFamilyProduct
import FluidTrim

/-! # G3. Products of centred responses on the common part of two histories -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {t u : ℝ} {U V : ℝ → Point d → ℝ}

theorem RegularCurve.g3Centered_on (M : Model d) (h : RegularCurve t U) (hu : u ≤ t) :
    RegularCurve u (g3Centered M U) := by
  have sub : Icc 0 u ⊆ Icc 0 t := Icc_subset_Icc_right hu
  obtain ⟨B,hB⟩ := h.2.1
  refine ⟨fun s hs => (h.1 _ (sub hs)).sub_const _, ⟨B+B, fun s hs x =>
    (abs_sub ..).trans (add_le_add (hB s (sub hs) x) (abs_fluidLiveMean M hs.1 (hB s (sub hs))))⟩,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,h₁⟩ := h.2.2 _ (half_pos hε)
  obtain ⟨η,hη,h₂⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (h.continuousOn_mean M)) _ (half_pos hε)
  refine ⟨min δ η, lt_min hδ hη,fun s hs v hv hd x => ?_⟩
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd
  have he := h₂ s (sub hs) v (sub hv) hd₂
  rw [Real.dist_eq] at he
  rw [g3Centered,g3Centered,sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add (h₁ s (sub hs) v (sub hv) hd₁ x) he.le).trans_eq
    (add_halves _))

private theorem centered_product (M : Model d) (h : RegularCurve t U) (g : RegularCurve u V)
    {s : ℝ} (hs : s ∈ Icc 0 (min t u)) :
    fluidLiveMean M s (fun x => g3Centered M U s x * g3Centered M V s x) =
      testCov (fluidLiveMean M s) (U s) (V s) := by
  let μ := M.prior.restrict {x | M.mass x < r s}
  have ht := show s ∈ Icc 0 t from ⟨hs.1,hs.2.trans (min_le_left ..)⟩
  have hu := show s ∈ Icc 0 u from ⟨hs.1,hs.2.trans (min_le_right ..)⟩
  have hi : MemLp (U s) 2 μ := .of_bound (h.1 s ht).aestronglyMeasurable _
    (ae_of_all _ (h.2.1.choose_spec s ht))
  have hj : MemLp (V s) 2 μ := .of_bound (g.1 s hu).aestronglyMeasurable _
    (ae_of_all _ (g.2.1.choose_spec s hu))
  let a := fluidLiveMean M s (U s)
  let b := fluidLiveMean M s (V s)
  have hz := fluidLiveMean_one M hs.1
  rw [fluidLiveMean_eq_setIntegral] at hz
  have he (x) : g3Centered M U s x * g3Centered M V s x =
      (U s x * V s x - b * U s x) - a * V s x + (a*b)*1 := by
    unfold g3Centered a b
    ring
  have hij : Integrable (fun x => U s x * V s x) μ := hi.integrable_mul hj
  have h1 : Integrable (fun x => U s x * V s x - b * U s x) μ := hij.sub ((hi.integrable (by norm_num)).const_mul b)
  have h2 := (hj.integrable (by norm_num)).const_mul a
  have h3 : Integrable (fun x => U s x * V s x - b * U s x - a * V s x) μ := h1.sub h2
  simp_rw [he]
  rw [fluidLiveMean_eq_setIntegral,integral_add h3 (integrable_const (a*b*1)),
    integral_sub h1 h2,integral_sub hij ((hi.integrable (by norm_num)).const_mul b),
    integral_const_mul,integral_const_mul,integral_const_mul, testCov]
  simp only [a,b,fluidLiveMean_eq_setIntegral, μ]
  linear_combination
    ((∫ x in {x | M.mass x < r s}, U s x ∂M.prior) / r s *
    ((∫ x in {x | M.mass x < r s}, V s x ∂M.prior) / r s)) * hz

def g3Product (t : ℝ) (U : ℝ → Point d → ℝ) (u : ℝ) (V : ℝ → Point d → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) :=
  ((∑ a : Label n, g3Centered M U 0 (ω.1 a) * g3Centered M V 0 (ω.1 a)) +
    ∑ j ∈ Finset.range (completed n (min t u)), g3Birth S U n j ω * g3Birth S V n j ω) / population n

set_option maxHeartbeats 600000 in
theorem g3Product_small (hrev : S.Reversible) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h : RegularCurve t U) (g : RegularCurve u V) :
    FamilySmall M (fun n ω => g3Product S t U u V n ω -
      generalDrivingCov M t (U 0) U u (V 0) V) := by
  have hm := le_min ht hu
  let F s x := g3Centered M U s x * g3Centered M V s x
  have hf : RegularCurve (min t u) F :=
    (h.g3Centered_on M (min_le_left ..)).mul (g.g3Centered_on M (min_le_right ..))
  have he : generalDrivingCov M t (U 0) U u (V 0) V =
      (∫ x, F 0 x ∂M.prior) + (∫ s in Ioo 0 (min t u), fluidLiveMean M s (F s)) := by
    have h0 : fluidLiveMean M 0 = fun w => ∫ x, w x ∂M.prior := by
      funext w
      have hx (x) : M.mass x < r 0 := by simpa [r] using M.mass_lt_one x
      simp only [fluidLiveMean,cutTest,ite_eq_left (hx _)]
      simp [r]
    have hc := centered_product M h g (show (0:ℝ) ∈ Icc 0 (min t u) from ⟨le_rfl,hm⟩)
    rw [h0] at hc
    exact congrArg₂ (· + ·) hc.symm (setIntegral_congr_fun measurableSet_Ioo
      (fun _ hs => (centered_product M h g (Ioo_subset_Icc_self hs)).symm))
  rw [he]
  have hh := FamilySmall.of_limit (M := M) (X := fun n ω => rowRaw S F (min t u) n ω -
      ((∫ x, F 0 x ∂M.prior) + (∫ s in Ioo 0 (min t u), fluidLiveMean M s (F s))))
    (fun n => (integrable_rowRaw S hm hf n).sub (integrable_const _)) (rowRaw_limit S hrev hm hf)
  exact hh.congr fun _ _ => rfl

end ParticleReview
