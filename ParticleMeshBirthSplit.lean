module

public import ParticleMeshBirthFreeze
public import ParticleE2Acceptance
import ParticleE2Peak
import ParticleScaleGeometry
import KernelInvariance

/-! # Copies and accepted proposals on a strict mesh cut

Joint continuity controls the atom on every label inside the cut.
The accepted component is a deterministic test of size O(1/N).
Strict-cut invariance identifies its mean up to the same continuity error. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a ε : ℝ} {m : Point d}

theorem mesh_holding_uniform (hm : M.V m = 0) (J : ℕ) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ s ∈ Icc (0:ℝ) J, ∀ x, M.mass x < b →
      |rareHolding M s x - rareHolding M s m| ≤ ε := by
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := (J:ℝ))).prod (isCompact_closedBall m 1)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous (continuous_rareHolding M).continuousOn) ε he
  obtain ⟨_,A,_,_,hb⟩ := scaleBalls M hm
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) M.dim
  have ht : Tendsto (fun s : ℝ => Real.exp (-s / (d:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (Nat.cast_pos.mpr hd))
  obtain ⟨u,hu,hd'⟩ := (hb.and ((ht.const_mul A).eventually_lt_const
    (show A * 0 < min δ 1 by rw [mul_zero]; positivity))).exists
  refine ⟨r u,exp_pos _,?_⟩
  intro s hs x hx
  have hx' := lt_min_iff.mp ((Metric.mem_closedBall.mp (hu.2 hx)).trans_lt hd')
  have h' := h (s,x) ⟨hs,Metric.mem_closedBall.mpr hx'.2.le⟩ (s,m)
    ⟨hs,Metric.mem_closedBall_self zero_le_one⟩ (by
      rw [Prod.dist_eq]; exact max_lt (by simpa using hδ) hx'.1)
  rw [Real.dist_eq] at h'
  exact h'.le

/-- Predicted probability with one holding coefficient at the minimizer. -/
def meshRate (M : Model d) (m : Point d) (a : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :=
  let h := rareHolding M (k / population n) m
  h * (RefreshSchedule.gaussian M).liveMean n ω k (rankMark M (a/population n)) +
    (1-h)*(a/population n)/remainingWeight n k

private theorem accepted_prior {t v h : ℝ} {D : Point d → ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hv : t ≤ v)
    (hD : Integrable D M.prior)
    (hb : ∀ x, |replacementTest M v (rankMark M t) x - h*rankMark M t x - D x| ≤
      ε * rankMark M t x) :
    |(∫ x, cutTest M v D x ∂M.prior) - (1-h)*t| ≤ ε*t := by
  let f := rankMark M t
  let g := replacementTest M v f
  let A := {x | M.mass x < v}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have hf := rankMark_measurable M t
  have bf := rankMark_bound M t
  have hi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ bf)
  have hj : Integrable g M.prior :=
    .of_bound (measurable_iterate_attemptTest M v M.T hf).aestronglyMeasurable 1
      (ae_of_all _ (abs_iterate_attemptTest_le M v M.T bf))
  have hcut : (∫ x in A, f x ∂M.prior) = t := by
    have e : A.indicator f = f := by
      ext x
      by_cases hx : x ∈ A
      · exact indicator_of_mem hx _
      rw [indicator_of_notMem hx]
      exact (ite_eq_right (hv.trans (le_of_not_gt hx)).not_gt).symm
    rw [← integral_indicator hA,e,integral_rankMark M ht]
  have heq : (∫ x in A, g x ∂M.prior) = t :=
    (integral_replacementTest_restrict M v hf bf).trans hcut
  have hl : |∫ x in A, g x - h*f x - D x ∂M.prior| ≤ ε*t := by
    apply abs_integral_le_integral_abs.trans
    apply (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      ((hi.integrableOn (s := A)).const_mul ε) (ae_of_all _ hb)).trans_eq
    rw [integral_const_mul,hcut]
  have hi' : IntegrableOn (fun x => g x - h*f x) A M.prior :=
    hj.integrableOn.sub (hi.integrableOn.const_mul h)
  rw [integral_sub hi' hD.integrableOn,
    integral_sub hj.integrableOn (hi.integrableOn.const_mul _),integral_const_mul,heq,hcut] at hl
  change |(∫ x, A.indicator D x ∂M.prior) - (1-h)*t| ≤ _
  rw [integral_indicator hA,abs_sub_comm,sub_mul,one_mul]
  exact hl

theorem mesh_frozen_split (M : Model d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Point d) (n k : ℕ) {a ε : ℝ},
      0 ≤ a → a/population n ≤ remainingWeight n k →
      (∀ x, M.mass x < a/population n →
        |rareHolding M (k/population n) x - rareHolding M (k/population n) m| ≤ ε) →
      ∃ D : Point d → ℝ, Measurable D ∧ (∀ x, |D x| ≤ C*(a/population n)) ∧
        ∀ ω : Noise M.toSamplerData n,
          |meshFrozen M a n ω k - meshRate M m a n ω k| ≤
            ε * (RefreshSchedule.gaussian M).liveMean n ω k (rankMark M (a/population n)) +
            (|remainingWeight n k * (RefreshSchedule.gaussian M).liveMean n ω k D -
              ∫ x, cutTest M (remainingWeight n k) D x ∂M.prior| +
                ε*(a/population n))/remainingWeight n k := by
  obtain ⟨K,hK,hk⟩ := gaussian_rank_proposal M
  refine ⟨M.T*K+1,by positivity,?_⟩
  intro m n k a ε ha hv hh
  let N := population n
  let t := a/N
  let v := remainingWeight n k
  let s := (k:ℝ)/N
  let h := rareHolding M s m
  let f := rankMark M t
  let g := replacementTest M v f
  let D := fun x => g x - rareHolding M s x*f x
  have hn : 0 < N := by unfold N population; positivity
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ha hn.le,hv.trans (Small.weight_one ..)⟩
  have hv' : 0 < v := exp_pos _
  have hm : Measurable D := (measurable_iterate_attemptTest M v M.T
    (rankMark_measurable M t)).sub (((measurable_rareHolding M).of_uncurry_left).mul
      (rankMark_measurable M t))
  have bd (x) : |D x| ≤ (M.T*K+1)*t := by
    have e := rareRemainder_iterate M s (rankMark_measurable M t)
      (fun y => ⟨rankMark_nonneg M t y,(le_abs_self _).trans (rankMark_bound M t y)⟩)
      (hk t ht) M.T x
    rw [show r s = v by unfold s v r remainingWeight N population; rw [neg_div]] at e
    rw [abs_of_nonneg (show 0 ≤ D x from e.1)]
    exact e.2.trans (by linarith only [ht.1])
  refine ⟨D,hm,bd,?_⟩
  have hb (x) : |g x - h*f x - D x| ≤ ε*f x := by
    rw [show g x - h*f x - D x = (rareHolding M s x-h)*f x by unfold D; ring,
      abs_mul,abs_of_nonneg (rankMark_nonneg M t x)]
    rcases lt_or_ge (M.mass x) t with hx|hx
    · exact mul_le_mul_of_nonneg_right (hh x hx) (rankMark_nonneg M t x)
    simp only [f,rankMark,cutTest,ite_eq_right hx.not_gt,mul_zero,le_refl]
  have hp := accepted_prior ht hv
    (Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ bd)) hb
  intro ω
  let L := (RefreshSchedule.gaussian M).liveMean n ω k
  have hl : |L g - h*L f - L D| ≤ ε*L f := by
    unfold L RefreshSchedule.liveMean
    rw [← mul_div_assoc,← mul_div_assoc,← sub_div,← sub_div,abs_div,
      abs_of_pos (by positivity : 0 < (n:ℝ)+2),Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun _ _ => hb _)) hn.le
  let μ := ∫ x, cutTest M v D x ∂M.prior
  have hu : |L D - (1-h)*t/v| ≤ (|v*L D - μ| + ε*t)/v := by
    rw [le_div_iff₀' hv',← abs_of_pos hv',← abs_mul,abs_of_pos hv',mul_sub,
      mul_div_cancel₀ _ hv'.ne']
    exact (abs_sub_le _ μ _).trans (add_le_add le_rfl hp)
  change |L g - (h*L f + (1-h)*t/v)| ≤ _
  rw [← sub_sub]
  exact (abs_sub_le _ (L D) _).trans (add_le_add hl hu)

end ParticleReview.Shrinking
