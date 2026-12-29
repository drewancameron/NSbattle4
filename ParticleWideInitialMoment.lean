module

public import ParticleGrowingDrivingDefs
public import Mathlib.Probability.Independence.Integration

/-! # Second and fourth moments of the centered initial sample

The initialization in G2T.19–21 is an iid prior cloud. For a centered
summand bounded by one, the normalized sum has variance v and fourth
moment at most 3v² + 1/N. This retains the variance dependence for the
small-time unit cut. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling EvidenceBounds
namespace ParticleReview.Growing.Wide

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem pow_bb {f : Ω → ℝ} (hf : BB f) (p : ℕ) : BB (fun x => f x ^ p) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨hf.meas.pow_const p, C^p, fun x => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC x) p

private theorem integrable_bb {f : Ω → ℝ} (hf : BB f) : Integrable f μ :=
  .of_bound hf.meas.aestronglyMeasurable _ (ae_of_all _ hf.bound.choose_spec)

private theorem add_moments {X Y : Ω → ℝ} (hx : BB X) (hy : BB Y)
    (hi : IndepFun X Y μ) (ex : (∫ ω, X ω ∂μ) = 0) (ey : (∫ ω, Y ω ∂μ) = 0) :
    (∫ ω, X ω + Y ω ∂μ) = 0 ∧
    (∫ ω, (X ω + Y ω)^2 ∂μ) = (∫ ω, X ω ^ 2 ∂μ) + (∫ ω, Y ω ^ 2 ∂μ) ∧
    (∫ ω, (X ω + Y ω)^4 ∂μ) = (∫ ω, X ω ^ 4 ∂μ) + (∫ ω, Y ω ^ 4 ∂μ) +
      6 * ((∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ)) := by
  have cross (a b : ℕ) :
      (∫ ω, X ω ^ a * Y ω ^ b ∂μ) = (∫ ω, X ω ^ a ∂μ) * (∫ ω, Y ω ^ b ∂μ) :=
    (hi.comp (measurable_id.pow_const a) (measurable_id.pow_const b)).integral_fun_mul_eq_mul_integral
      (hx.meas.pow_const a).aestronglyMeasurable (hy.meas.pow_const b).aestronglyMeasurable
  have ix (p) := integrable_bb (μ := μ) (pow_bb hx p)
  have iy (p) := integrable_bb (μ := μ) (pow_bb hy p)
  have ic (a b) := integrable_bb (μ := μ) ((pow_bb hx a).mul (pow_bb hy b))
  have ia {u v : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
      Integrable (fun ω => u ω + v ω) μ := hu.add hv
  refine ⟨?_,?_,?_⟩
  · rw [integral_add (integrable_bb hx) (integrable_bb hy), ex, ey, zero_add]
  · simp_rw [show ∀ x y : ℝ, (x+y)^2 = (x^2+y^2) + 2*(x^1*y^1) by intros; ring]
    rw [integral_add (ia (ix 2) (iy 2)) ((ic 1 1).const_mul _), integral_add (ix 2) (iy 2),
      integral_const_mul, cross]
    simp [ex]
  · simp_rw [show ∀ x y : ℝ, (x+y)^4 = ((x^4+y^4) + 6*(x^2*y^2)) +
        4*(x^3*y^1 + x^1*y^3) by intros; ring]
    rw [integral_add (ia (ia (ix 4) (iy 4)) ((ic 2 2).const_mul _))
        ((ia (ic 3 1) (ic 1 3)).const_mul _),
      integral_add (ia (ix 4) (iy 4)) ((ic 2 2).const_mul _), integral_add (ix 4) (iy 4),
      integral_const_mul, integral_const_mul, integral_add (ic 3 1) (ic 1 3),
      cross, cross, cross]
    simp [ex,ey]

private theorem sum_moments {ι : Type*} (X : ι → Ω → ℝ) (hi : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, |X i ω| ≤ 1)
    (he : ∀ i, (∫ ω, X i ω ∂μ) = 0) {v : ℝ} (hv : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) = v)
    (s : Finset ι) :
    let Y ω := ∑ i ∈ s, X i ω
    (∫ ω, Y ω ∂μ) = 0 ∧ (∫ ω, Y ω ^ 2 ∂μ) = s.card * v ∧
      (∫ ω, Y ω ^ 4 ∂μ) ≤ s.card + 3 * (s.card : ℝ)^2 * v^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    let Y ω := ∑ j ∈ s, X j ω
    have hY : BB Y := by
      refine ⟨Finset.measurable_sum _ (fun j _ => hm j), s.card, fun ω => ?_⟩
      exact (Finset.abs_sum_le_sum_abs ..).trans
        ((Finset.sum_le_sum fun j _ => hb j ω).trans_eq (by simp))
    have hI : IndepFun Y (X i) μ := by
      rw [show Y = ∑ j ∈ s, X j by funext ω; exact (Finset.sum_apply ..).symm]
      exact hi.indepFun_finsetSum_of_notMem hm his
    have hX : BB (X i) := ⟨hm i,1,hb i⟩
    have h4 : (∫ ω, X i ω ^ 4 ∂μ) ≤ 1 := by
      refine (integral_mono (integrable_bb (pow_bb hX 4)) (integrable_const (1:ℝ)) ?_).trans_eq
        (by simp)
      intro ω
      apply (le_abs_self _).trans
      rw [abs_pow]
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hb i ω) 4
    obtain ⟨h0,h2,hq⟩ := add_moments hY hX hI ih.1 (he i)
    have eq (ω) : (∑ j ∈ insert i s, X j ω) = Y ω + X i ω := by
      rw [Finset.sum_insert his, add_comm]
    simp only [eq, h0, h2, hq, hv, Finset.card_insert_of_notMem his, Nat.cast_add, Nat.cast_one]
    have ey : (∫ ω, Y ω ^ 2 ∂μ) = s.card * v := ih.2.1
    have by4 : (∫ ω, Y ω ^ 4 ∂μ) ≤ s.card + 3 * (s.card : ℝ)^2 * v^2 := ih.2.2
    rw [ey]
    exact ⟨trivial, by ring, by nlinarith only [by4,h4,sq_nonneg v]⟩
end
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- These three moments only use the prior component of the actual row. -/
theorem initial_moments (k : Width n) {f : Point d → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x - ∫ z, f z ∂M.prior| ≤ 1)
    (he : (∫ x, f x - ∫ z, f z ∂M.prior ∂M.prior) = 0)
    {v : ℝ} (hv : (∫ x, (f x - ∫ z, f z ∂M.prior)^2 ∂M.prior) = v) :
    let Y ω := centeredRecord S k ω 0 f
    (∫ ω, Y ω ∂runLaw M k) = 0 ∧ (∫ ω, Y ω ^ 2 ∂runLaw M k) = v ∧
      (∫ ω, Y ω ^ 4 ∂runLaw M k) ≤ 1 / population n + 3 * v^2 := by
  intro Y
  let N := population n
  let μ := Measure.pi fun _ : Label n => M.prior
  let g x := f x - ∫ z, f z ∂M.prior
  let X (i : Label n) (z : Label n → Point d) := g (z i)
  let Z (z : Label n → Point d) := ∑ i, X i z
  have hN : 0 < N := by unfold N population; positivity
  have hg : Measurable g := hf.sub_const _
  have hi : iIndepFun X μ := iIndepFun_pi (X := fun _ => g) (fun _ => hg.aemeasurable)
  have hmap (i : Label n) {u : Point d → ℝ} (hu : Measurable u) :
      (∫ z, u (z i) ∂μ) = ∫ x, u x ∂M.prior := by
    have h := measurePreserving_eval (fun _ : Label n => M.prior) i
    exact (integral_map h.measurable.aemeasurable hu.aestronglyMeasurable).symm.trans
      (by rw [h.map_eq])
  have h := sum_moments X hi (fun _ => hg.comp (measurable_pi_apply _)) (fun _ _ => hb _)
    (fun i => (hmap i hg).trans he) (fun i => (hmap i (hg.pow_const 2)).trans hv) Finset.univ
  have hc : (Finset.univ.card (α := Label n) : ℝ) = N := by simp [Label,N,population]
  change (∫ z, Z z ∂μ) = 0 ∧ (∫ z, Z z ^ 2 ∂μ) = _ ∧ (∫ z, Z z ^ 4 ∂μ) ≤ _ at h
  rw [hc] at h
  have hY (ω) : Y ω = Z ω.1 / Real.sqrt N := by
    rw [show Y ω = _ from centeredRecord_zero S k ω f]
    simp only [Z,X,g,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hc]
    change Real.sqrt N * ((∑ i, f (ω.1 i)) / N - _) = _
    field_simp
    rw [Real.sq_sqrt hN.le]
  have hproj (u : (Label n → Point d) → ℝ) :
      (∫ ω, u ω.1 ∂runLaw M k) = ∫ z, u z ∂μ := by
    unfold runLaw
    rw [integral_fun_fst, probReal_univ, one_smul]
  simp only [hY,div_pow,integral_div,Real.sq_sqrt hN.le]
  rw [hproj, hproj (fun z => Z z ^ 2), hproj (fun z => Z z ^ 4), h.1, h.2.1,zero_div,
    mul_div_cancel_left₀ _ hN.ne', show Real.sqrt N ^ 4 = N^2 by rw [show (4:ℕ) = 2*2 from rfl,
      pow_mul, Real.sq_sqrt hN.le]]
  refine ⟨rfl,rfl,(div_le_div_of_nonneg_right h.2.2 (sq_nonneg _)).trans_eq ?_⟩
  change (N+3*N^2*v^2)/N^2 = 1/N+3*v^2
  field_simp

end ParticleReview.Growing.Wide
