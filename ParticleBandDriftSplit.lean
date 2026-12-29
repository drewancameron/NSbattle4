module

public import ParticleBandDriftLive
import KernelInvariance

/-! # Exact centering of the variable holding probability

Separate the variation of the holding atom inside the cut from paths
with an accepted proposal. Invariance identifies the sum of the two
centers exactly, even when the acceptance probabilities vary in space. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking.Peak
variable {d : ℕ} {M : Model d} {m : Point d} {n i : ℕ} {a v ε : ℝ}

private theorem cut_rank (ha : a ∈ Icc (0:ℝ) 1) (hv : a ≤ v) :
    (∫ x, cutTest M v (rankMark M a) x ∂M.prior) = a ∧
    (∫ x, cutTest M v (replacementTest M v (rankMark M a)) x ∂M.prior) = a := by
  let f := rankMark M a
  let g := replacementTest M v f
  let A := {x | M.mass x < v}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have he : A.indicator f = f := by
    ext x
    by_cases hx : x ∈ A
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx]
    exact (ite_eq_right (hv.trans (le_of_not_gt hx)).not_gt).symm
  change (∫ x, A.indicator f x ∂M.prior) = a ∧ (∫ x, A.indicator g x ∂M.prior) = a
  rw [integral_indicator hA,integral_indicator hA,show (∫ x in A, g x ∂M.prior) =
    ∫ x in A, f x ∂M.prior from integral_replacementTest_restrict M v
      (rankMark_measurable M a) (rankMark_bound M a),← integral_indicator hA,he]
  exact ⟨integral_rankMark M ha,integral_rankMark M ha⟩

theorem centered_split (M : Model d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : Point d} {n i : ℕ} {a ε : ℝ},
      0 < a → a ≤ remainingWeight n i → 0 < ε →
      (∀ x, M.mass x < a →
        |rareHolding M (i/population n) x - rareHolding M (i/population n) m| ≤ ε) →
      ∃ H D : Point d → ℝ, Measurable H ∧ (∀ x, |H x| ≤ 1) ∧
        (∀ x, a ≤ M.mass x → H x = 0) ∧ Measurable D ∧ (∀ x, |D x| ≤ 1) ∧
        ∀ ω : Noise M.toSamplerData n,
          let L := (RefreshSchedule.gaussian M).liveMean n ω i
          let v := remainingWeight n i
          bandFrozen M a n ω i - a/v - rareHolding M (i/population n) m *
              (L (rankMark M a) - a/v) =
            ε * (L H - (∫ x, H x ∂M.prior)/v) +
            C*a * (L D - (∫ x, cutTest M v D x ∂M.prior)/v) := by
  obtain ⟨K,hK,hk⟩ := gaussian_rank_proposal M
  let C := M.T*K+1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro m n i a ε ha hv he hh
  let v := remainingWeight n i
  let s := (i:ℝ)/population n
  let h := rareHolding M s m
  let f := rankMark M a
  let g := replacementTest M v f
  let H := fun x => ((rareHolding M s x-h)*f x)/ε
  let D := fun x => (g x-rareHolding M s x*f x)/(C*a)
  have ht : a ∈ Icc (0:ℝ) 1 := ⟨ha.le,hv.trans (Small.weight_one ..)⟩
  have hf := rankMark_measurable M a
  have bf := rankMark_bound M a
  have hr : Measurable (rareHolding M s) := (measurable_rareHolding M).of_uncurry_left
  have hH : Measurable H := (((hr.sub_const h).mul hf).div_const ε)
  have hD : Measurable D := ((measurable_iterate_attemptTest M v M.T hf).sub
    (hr.mul hf)).div_const _
  have sH (x) (hx : a ≤ M.mass x) : H x = 0 := by
    simp only [H,f,rankMark,cutTest,ite_eq_right hx.not_gt,mul_zero,zero_div]
  have bH (x) : |H x| ≤ 1 := by
    rcases lt_or_ge (M.mass x) a with hx|hx
    · unfold H
      rw [abs_div,abs_of_pos he,div_le_one he,show f x = 1 from ite_eq_left hx,mul_one]
      exact hh x hx
    · simp [sH x hx]
  have bD (x) : |D x| ≤ 1 := by
    have e := rareRemainder_iterate M s hf
      (fun y => ⟨rankMark_nonneg M a y,(le_abs_self _).trans (bf y)⟩) (hk a ht) M.T x
    rw [show r s = v by unfold s v r remainingWeight population; rw [neg_div]] at e
    unfold D
    rw [abs_div,abs_of_pos (mul_pos hC ha),div_le_one (mul_pos hC ha),abs_of_nonneg (show 0 ≤ g x - rareHolding M s x * f x from e.1)]
    exact e.2.trans (by unfold C; linarith only [ha])
  refine ⟨H,D,hH,bH,sH,hD,bD,?_⟩
  have heq (x) : g x = h*f x + ε*H x + C*a*D x := by
    unfold H D
    rw [mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ (mul_pos hC ha).ne']
    ring
  have heq' (x) : cutTest M v g x = h*cutTest M v f x + ε*H x + C*a*cutTest M v D x := by
    unfold cutTest
    split
    · exact heq x
    · rename_i hx
      simp [sH x (hv.trans (le_of_not_gt hx))]
  have hint {F : Point d → ℝ} (hF : Measurable F) (bF : ∀ x, |F x| ≤ 1) :
      Integrable (cutTest M v F) M.prior := by
    have hm : Measurable (cutTest M v F) := Measurable.ite
      (measurableSet_lt M.measurable_mass measurable_const) hF measurable_const
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact ae_of_all _ fun x => by simp only [Real.norm_eq_abs,cutTest]; split <;> simp [bF]
  have iH : Integrable H M.prior := .of_bound hH.aestronglyMeasurable 1 (ae_of_all _ bH)
  have if' := (hint hf bf).const_mul h
  have iD := (hint hD bD).const_mul (C*a)
  obtain ⟨hf',hg'⟩ := cut_rank (M := M) ht hv
  change (∫ x, cutTest M v g x ∂M.prior) = a at hg'
  simp_rw [heq'] at hg'
  have iSum : Integrable (fun x => h*cutTest M v f x + ε*H x) M.prior := if'.add (iH.const_mul ε)
  rw [integral_add iSum iD,integral_add if' (iH.const_mul ε),
    integral_const_mul,integral_const_mul,integral_const_mul,hf'] at hg'
  intro ω L w
  have heL : L g = h*L f + ε*L H + C*a*L D := by
    simp only [L,RefreshSchedule.liveMean,heq,Finset.sum_add_distrib,← Finset.mul_sum,
      add_div,← mul_div_assoc]
  change L g - a/v - h*(L f - a/v) = ε*(L H - _/v) + C*a*(L D - _/v)
  rw [heL]
  have hvol : 0 < v := exp_pos _
  field_simp
  linarith only [hg']

end ParticleReview.Shrinking.Peak
