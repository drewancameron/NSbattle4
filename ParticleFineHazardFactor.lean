module

public import ParticleLateRareMinor
public import EvidenceTransitionQuadrature
public import ParticleScaleGeometry
import all ParticleLateRareMinor
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! # Local move density near the likelihood maximum

With respect to the prior, the density of the admitted move is the
Gaussian proposal density divided by the larger of the two prior
densities. Differentiability bounds both choices of denominator, even
where the maximum itself is nonsmooth. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric Real NestedSampling
open scoped Topology MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d}

/-- Leading rate of entering a small strict rank cut from outside,
per replacement and per unit prior mass, at a peak x. -/
def fineRate (x : Point d) : ℝ :=
  (M.T : ℝ) * (M.toSamplerData.proposalDensity 0 / M.p x)

theorem fineRate_pos (x : Point d) : 0 < fineRate M x :=
  mul_pos (Nat.cast_pos.mpr M.T_pos) (div_pos (density_pos _ _) (M.p_pos _))

private theorem fine_proposal_deriv (D : SamplerData d) :
    Differentiable ℝ D.proposalDensity := by
  have hg : Differentiable ℝ (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt D.S)⁻¹)
  have hl : Differentiable ℝ L := L.differentiable
  unfold SamplerData.proposalDensity
  apply Differentiable.const_mul
  suffices ∀ s : Finset (Fin d), Differentiable ℝ (fun y => ∏ i ∈ s, gaussianPDFReal 0 1 (L y i))
      from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hg.comp ((differentiable_piLp 2).mp hl i)).mul ih

private theorem fine_factor_local (x : Point d) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ u v : Point d, ∀ b : ℝ, b < δ →
      dist u x ≤ b → dist v x ≤ b →
      |priorMoveFactor M M.toSamplerData.proposalDensity u v -
        M.toSamplerData.proposalDensity 0 / M.p x| ≤ C * b := by
  let F := fun z : Point d × Point d => M.toSamplerData.proposalDensity z.1 / M.p z.2
  have hf : Differentiable ℝ F := by
    have hg := fine_proposal_deriv M.toSamplerData
    have hp := M.p_smooth.differentiable (by decide)
    have hf₁ := hg.comp (show Differentiable ℝ (Prod.fst : Point d × Point d → Point d) from
      differentiable_fst)
    have hf₂ := hp.comp (show Differentiable ℝ (Prod.snd : Point d × Point d → Point d) from
      differentiable_snd)
    simp only [F,div_eq_mul_inv]
    exact hf₁.mul (hf₂.inv (fun _ => (M.p_pos _).ne'))
  obtain ⟨C,hC,h⟩ := (hf (0,x)).isBigO_sub.exists_pos
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h.bound
  refine ⟨2*C,δ/2,by positivity,by positivity,?_⟩
  intro u v b hsmall hu hv
  have hpos := dist_nonneg.trans hu
  have hw : dist (v-u) 0 ≤ 2*b := by
    rw [dist_zero_right,← dist_eq_norm,two_mul]
    exact (dist_triangle_right v u x).trans (add_le_add hv hu)
  have hbound (w : Point d) (hw' : dist w x ≤ b) :
      |M.toSamplerData.proposalDensity (v-u) / M.p w -
        M.toSamplerData.proposalDensity 0 / M.p x| ≤ 2*C*b := by
    have hd : dist (v-u,w) (0,x) ≤ 2*b :=
      max_le hw (hw'.trans (by linarith only [hpos]))
    have hk := hb (y := (v-u,w)) (hd.trans_lt (by linarith only [hsmall]))
    rw [Real.norm_eq_abs,← dist_eq_norm] at hk
    exact hk.trans ((mul_le_mul_of_nonneg_left hd hC.le).trans_eq (by ring))
  unfold priorMoveFactor
  rcases le_total (M.p u) (M.p v) with h|h
  · rw [max_eq_right h]; exact hbound v hv
  · rw [max_eq_left h]; exact hbound u hu

/-- A closed current cloud still has a shrinking spatial diameter.
The doubled rank permits atoms in the empirical ranks at q. -/
private theorem fine_factor_radius (hx : M.V x = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ u : Point d, M.mass u ≤ q →
      dist u x ≤ A * q^(1/(d:ℝ)) := by
  obtain ⟨_,A,_,hA,h⟩ := scaleBalls M hx
  have ht : Tendsto (fun q : ℝ => 2*q) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using
        (show Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (2:ℝ)
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact mul_pos two_pos (show 0 < q from hq)
  have hl := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)
  refine ⟨A * (2:ℝ)^(1/(d:ℝ)),by positivity,?_⟩
  filter_upwards [hl.eventually h,self_mem_nhdsWithin] with q hs hq
  intro u hu
  have hp : 0 < q := hq
  simp only [Function.comp_apply,r,neg_neg,Real.exp_log (mul_pos two_pos hp)] at hs
  have hh := mem_closedBall.mp (hs.2 (show M.mass u < 2*q by linarith only [hu,hp]))
  rw [mul_assoc A, ← Real.mul_rpow two_pos.le hp.le,Real.rpow_def_of_pos
    (mul_pos two_pos hp),mul_one_div]
  exact hh

theorem fine_factor_bound (hx : M.V x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ u v : Point d,
      M.mass u ≤ q → M.mass v ≤ q →
      |priorMoveFactor M M.toSamplerData.proposalDensity u v -
        M.toSamplerData.proposalDensity 0 / M.p x| ≤ C * q^(1/(d:ℝ)) := by
  obtain ⟨C,δ,hC,hδ,h⟩ := fine_factor_local M x
  obtain ⟨A,hA,hr⟩ := fine_factor_radius M hx
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have ht : Tendsto (fun q : ℝ => A * q^(1/(d:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by positivity : 1 / (d:ℝ) ≠ 0),mul_zero] using
      ((show Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const
        (Or.inr (by positivity : 0 ≤ 1 / (d:ℝ)))).const_mul A
  refine ⟨C*A,by positivity,?_⟩
  filter_upwards [hr,ht.eventually_lt_const hδ] with q hq hs
  intro u v hu hv
  rw [mul_assoc C]
  exact h u v _ hs (hq u hu) (hq v hv)

end ParticleReview.Shrinking
