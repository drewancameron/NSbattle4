module

public import ParticleBandHighDrift
public import ParticleModeratePeakFrozen
import all ParticleLateCutoffDrift

/-! # Two normalizations of the same live move

Use the inner-cut estimate for the restriction of the move to the cut.
Its complement is small in supremum norm. On the prefix divide by two,
and on the late interval divide by a constant times the reference mass. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.High
open Real
open ParticleReview.Shrinking.Small (weight_one before_cut)
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {n i : ℕ}
    {a η C A B : ℝ} {E : Set (Noise M.toSamplerData n)} {f : Point d → ℝ}

def AtIndex (S : RefreshSchedule M) (n i : ℕ) (a : ℝ)
    (E : Set (Noise M.toSamplerData n)) (B : ℝ) : Prop :=
  ∀ {g : Point d → ℝ}, Measurable g → (∀ x, |g x| ≤ 1) →
    (∀ x, a ≤ M.mass x → g x = 0) →
    Cap (runLaw M.toSamplerData n)
      (E.indicator fun ω => |gridTotal S g n ω i - ∫ x, g x ∂M.prior|) B

private theorem split_at (hc : AtIndex S n i a E B) (h : TotalControl S n A)
    (hη : 0 < η) (ha : a ≤ remainingWeight n i)
    (hE : ∀ ω ∈ E, a ≤ S.currentMass n ω i)
    {g : Point d → ℝ} (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    (hs : ∀ x, a ≤ M.mass x → |g x| ≤ η)
    (hz : (∫ x, cutTest M (remainingWeight n i) g x ∂M.prior) = 0) :
    Cap (runLaw M.toSamplerData n)
      (E.indicator fun ω => |remainingWeight n i * S.liveMean n ω i g|)
      (B + η * (A + A)) := by
  let v := remainingWeight n i
  let G := cutTest M a g
  let H := fun x => (g x - G x) / η
  have hG : Measurable G := Measurable.ite
    (measurableSet_lt M.measurable_mass measurable_const) hg measurable_const
  have bG (x) : |G x| ≤ 1 := by unfold G cutTest; split <;> simp [bg]
  have zG (x) (hx : a ≤ M.mass x) : G x = 0 := ite_eq_right hx.not_gt
  have hH : Measurable H := (hg.sub hG).div_const _
  have bH (x) : |H x| ≤ 1 := by
    rw [show H x = _ from rfl,abs_div,abs_of_pos hη,div_le_iff₀ hη,one_mul]
    rcases lt_or_ge (M.mass x) a with hx | hx
    · simpa only [G,cutTest,ite_eq_left hx,sub_self,abs_zero] using hη.le
    · simpa only [zG x hx,sub_zero] using hs x hx
  have he (x) : g x = G x + η * H x := by
    unfold H
    rw [mul_div_cancel₀ _ hη.ne']
    ring
  have hei (x) : cutTest M v g x = G x + η * cutTest M v H x := by
    unfold cutTest
    split
    · exact he x
    · rename_i hn
      rw [zG x (ha.trans (le_of_not_gt hn)),mul_zero,add_zero]
  have hi : Integrable G M.prior :=
    .of_bound hG.aestronglyMeasurable 1 (ae_of_all _ bG)
  have hj : Integrable (cutTest M v H) M.prior := by
    have hm : Measurable (cutTest M v H) := Measurable.ite
      (measurableSet_lt M.measurable_mass measurable_const) hH measurable_const
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact ae_of_all _ fun x => by simp only [Real.norm_eq_abs,cutTest]; split <;> simp [bH]
  change (∫ x, cutTest M v g x ∂M.prior) = 0 at hz
  simp_rw [hei] at hz
  rw [integral_add hi (hj.const_mul η),integral_const_mul] at hz
  apply ((hc hG bG zG).add ((h.live hH bH i).mul hη.le)).upper
  intro ω
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω,indicator_of_mem hω,(before_cut (hE ω hω) zG).1]
    have heL : S.liveMean n ω i g = S.liveMean n ω i G + η * S.liveMean n ω i H := by
      simp only [RefreshSchedule.liveMean,he,Finset.sum_add_distrib,← Finset.mul_sum,
        add_div,← mul_div_assoc]
    rw [show remainingWeight n i * S.liveMean n ω i g =
        (v * S.liveMean n ω i G - ∫ x, G x ∂M.prior) +
        η * (v * S.liveMean n ω i H - ∫ x, cutTest M v H x ∂M.prior) by
          rw [heL]; change v * _ = _; linarith only [hz]]
    apply (abs_add_le ..).trans
    rw [abs_mul η,abs_of_pos hη]
  · rw [indicator_of_notMem hω,indicator_of_notMem hω,zero_add]
    positivity

theorem inner_move (h : Small.Kernel M C) (ht : TotalControl (.gaussian M) n A)
    (hc : AtIndex (.gaussian M) n i a E B)
    (hη : 0 < η) (ha : 0 ≤ a) (haη : a ≤ η^2)
    (hv : η < remainingWeight n i) (hv' : 2 * remainingWeight n i ≤ r 1)
    (hE : ∀ ω ∈ E, a ≤ (RefreshSchedule.gaussian M).currentMass n ω i)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hs : ∀ x, a ≤ M.mass x → f x = 0) :
    Cap (runLaw M.toSamplerData n)
      (E.indicator fun ω => |(RefreshSchedule.gaussian M).liveMean n ω i
        (moveMark M f (remainingWeight n i))|)
      (C * (B + η * (A + A))) := by
  let v := remainingWeight n i
  let g := fun x => moveMark M f v x / (C*v)
  have hC := h.walk.pos
  have hp : 0 < v := Real.exp_pos _
  have hηv : η < v := hv
  have he : a ≤ v := by nlinarith [weight_one n i,show v ≤ 1 from weight_one n i]
  have hsmall := (h.small ⟨ha,he.trans (show v ≤ r 1 by change 2*v ≤ _ at hv'; linarith)⟩ hf bf hs).1
  have hg : Measurable g := (measurable_moveMark M hf v).div_const _
  have bg (x) : |g x| ≤ 1 := by
    unfold g
    rw [abs_div,abs_of_pos (mul_pos hC hp),div_le_iff₀ (mul_pos hC hp),one_mul]
    exact h.walk.mark hf bf hp.le hv' x
  have sg (x) (hx : a ≤ M.mass x) : |g x| ≤ η := by
    unfold g
    rw [abs_div,abs_of_pos (mul_pos hC hp),div_le_iff₀ (mul_pos hC hp),
      moveMark,hs x hx,sub_zero]
    apply (hsmall v x).trans
    rw [show rankMark M a x = 0 from ite_eq_right hx.not_gt,zero_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hC.le
  have hz : (∫ x, cutTest M v g x ∂M.prior) = 0 := by
    have hh (x) : cutTest M v g x = cutTest M v (moveMark M f v) x / (C*v) := by
      unfold cutTest g
      split <;> simp
    simp_rw [hh]
    rw [integral_div,moveMark_zero M hf bf,zero_div]
  apply ((split_at hc ht hη he hE hg bg sg hz).mul hC.le).upper
  intro ω
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω,indicator_of_mem hω]
    let L := (RefreshSchedule.gaussian M).liveMean n ω i
    have hL : L g = L (moveMark M f v) / (C*v) := by
      simp only [L,RefreshSchedule.liveMean,g,← Finset.sum_div]
      ring
    change |L (moveMark M f v)| ≤ C * |v * L g|
    rw [hL,← abs_of_pos hC,← abs_mul,abs_of_pos hC,← mul_assoc,mul_div_cancel₀ _ (mul_pos hC hp).ne']
  · simp only [indicator_of_notMem hω,mul_zero,le_refl]

theorem frozen_bound (M : Model d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n i : ℕ} {a η A B : ℝ} {E : Set (Noise M.toSamplerData n)},
      TotalControl (.gaussian M) n (A / sqrt (population n)) →
      AtIndex (.gaussian M) n i a E (B / sqrt (population n)) →
      0 ≤ a → a ≤ η → 0 < η → a ≤ remainingWeight n i →
      (∀ ω ∈ E, a ≤ (RefreshSchedule.gaussian M).currentMass n ω i) →
      ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ x, a ≤ M.mass x → f x = 0) →
      Cap (runLaw M.toSamplerData n)
        (E.indicator fun ω => sqrt (population n) * (eventWeight n (i+1) *
          |(RefreshSchedule.gaussian M).liveMean n ω i (moveMark M f (remainingWeight n i))|))
        ((2*B + C*A*η)/population n) := by
  obtain ⟨D,hD,hp⟩ := gaussian_rank_proposal M
  let c := 1 + M.T*D
  have hc : 0 < c := by unfold c; positivity
  refine ⟨4*c,by positivity,?_⟩
  intro n i a η A B E ht hi ha hae hη hv hE f hf bf hs
  let S := RefreshSchedule.gaussian M
  let N := population n
  let R := sqrt N
  let v := remainingWeight n i
  let g := fun x => moveMark M f v x / 2
  have hn : 0 < N := by unfold N population; positivity
  have hr : 0 < R := by unfold R; positivity
  have hm : Measurable g := (measurable_moveMark M hf v).div_const _
  have bg (x) : |g x| ≤ 1 := by
    unfold g moveMark
    rw [abs_div,abs_of_pos (two_pos : (0:ℝ)<2),div_le_one two_pos]
    linarith only [abs_sub (replacementTest M v f x) (f x),bf x,
      show |replacementTest M v f x| ≤ 1 from abs_iterate_attemptTest_le M v M.T bf x]
  have sg (x) (hx : a ≤ M.mass x) : |g x| ≤ c*η := by
    have hu : |replacementTest M v f x| ≤ rankMark M a x + M.T*D*a :=
      inner_walk_bound (hp a ⟨ha,hv.trans (weight_one ..)⟩) bf hs M.T v x
    rw [rankMark,cutTest,ite_eq_right hx.not_gt] at hu
    unfold g moveMark c
    rw [hs x hx,sub_zero,abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith only [hu,hη,mul_le_mul_of_nonneg_left hae (show 0 ≤ M.T*D by positivity),
      show 0 ≤ M.T*D*η by positivity]
  have hz : (∫ x, cutTest M v g x ∂M.prior) = 0 := by
    have hh (x) : cutTest M v g x = cutTest M v (moveMark M f v) x / 2 := by
      unfold cutTest g
      split <;> simp
    simp_rw [hh]
    rw [integral_div,moveMark_zero M hf bf,zero_div]
  have h := split_at hi ht (mul_pos hc hη) hv hE hm bg sg hz
  apply ((h.mul (by positivity : 0 ≤ 2*R/N)).weaken (le_of_eq (show
    2*R/N*(B/R+c*η*(A/R+A/R)) = (2*B+4*c*A*η)/N by field_simp; ring))).upper
  intro ω
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω,indicator_of_mem hω]
    have he : S.liveMean n ω i g = S.liveMean n ω i (moveMark M f v) / 2 := by
      simp only [RefreshSchedule.liveMean,g,← Finset.sum_div]
      ring
    change R * (eventWeight n (i+1) * |S.liveMean n ω i (moveMark M f v)|) ≤
      2*R/N * |v * S.liveMean n ω i g|
    rw [he,abs_mul,abs_of_pos (by exact Real.exp_pos _ : 0 < v),abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (relative_width n i)
      (abs_nonneg _)) hr.le).trans_eq (by change R*(v/N * _) = _; ring)
  · simp only [indicator_of_notMem hω,mul_zero,le_refl]

end ParticleReview.Shrinking.High
