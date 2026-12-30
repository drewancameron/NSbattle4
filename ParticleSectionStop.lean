module

public import ParticleSliceLocal
public import ParticlePoolPrior
import all StoppingConsistency

/-! # First strict hit from uniform direct gap control

Only the deterministic centre is monotone. A negative terminal gap forces
a hit by the deadline. A hit too far to the left requires a deviation of
at least the positive gap at the lower bracket. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Menu Location

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {a δ : ℝ}

omit [IsProbabilityMeasure π] in
theorem section_gap_antitone (z : X → ℝ) (h0 : ∀ x, 0 ≤ L x)
    (hi : Integrable L π) (hδ : 0 < δ) : Antitone (gapCentre π z L δ) := by
  intro s t hst
  have h : r t ≤ r s := Real.exp_le_exp.mpr (neg_le_neg hst)
  have hr (v : ℝ) : 0 < r v := Real.exp_pos _
  rw [gapCentre,gapCentre,cutMean,cutMean,mul_div_cancel₀ _ (hr t).ne',
    mul_div_cancel₀ _ (hr s).ne',sub_le_sub_iff_right]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi.integrableOn (ae_of_all _ h0)
      (ae_of_all _ fun _ hx => lt_of_lt_of_le hx h)) (by positivity)

private theorem small_subset {E A : ∀ n, Set (History X n)}
    (he : Slice.Small π μ z F E) (ha : ∀ᶠ n in atTop, A n ⊆ E n) :
    Slice.Small π μ z F A := by
  intro p
  refine squeeze_zero' (.of_forall fun _ => mul_nonneg (by unfold population; positivity)
    measureReal_nonneg) ?_ (he p)
  filter_upwards [ha] with n hn
  exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.preimage_mono hn))
    (by unfold population; positivity)

private theorem small_prob {E : ∀ n, Set (History X n)} (he : Slice.Small π μ z F E) :
    Tendsto (fun n => Pool.directLaw π μ n (Pool.directHistory z F n ⁻¹' E n)) atTop (𝓝 0) := by
  simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal (he 0)

/-- Uniform gap control suffices for the direct first strict hit, including
the zero fallback and all fixed deadlines past the crossing. -/
theorem section_stop [StandardBorelSpace X]
    (hz : Measurable z) (hu : π.map z = unitDraw) (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < a)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2)) (hδ : 0 < δ)
    (hgap : ∀ {H ε : ℝ}, 0 ≤ H → 0 < ε → Slice.Small π μ z F
      (fun n => {P | ∃ j ≤ NestedSampling.completed n H, ε ≤
        |History.gap z L δ n j P - gapCentre π z L δ (j / population n)|})) :
    0 < (∫ x, L x ∂π) ∧ ∃ t, Pool.DirectStop π μ z F L δ t ∧
      (∀ {H : ℝ}, t < H → Slice.Small π μ z F (Slice.missed z L δ H)) ∧
      (∀ {ε : ℝ}, 0 < ε → Slice.Small π μ z F
        (fun n => {P | ε ≤ |(History.index z L δ n P : ℝ) / population n - t|})) := by
  obtain ⟨B,hb⟩ := hb
  obtain ⟨D⟩ := exists_lift _ (Conull.plane_uniform (show 0 < (1 : ℕ) by decide)) π z hz hu
    (fun (_ : Unit) _ => Kernel.const X π) (fun _ _ => inferInstance)
    (fun _ _ => Pool.const_reversible π)
  obtain ⟨hp,t,ht,he,hl,hr⟩ := D.targetCrossing hz hL h0 hb ha ha1 hs hδ
  have hi : Integrable L π := .of_bound hL.aestronglyMeasurable B (ae_of_all _ hb)
  have hm := section_gap_antitone z h0 hi hδ
  have miss {H : ℝ} (hH : t < H) : Slice.Small π μ z F (Slice.missed z L δ H) := by
    obtain ⟨c,htc,hcH⟩ := exists_between hH
    refine small_subset (hgap (ht.trans hH).le (neg_pos.mpr (hr c htc))) ?_
    filter_upwards [NestedSampling.eventually_completed_between (ht.trans htc) hcH] with n hn
    let j := NestedSampling.completed n H
    have hj : 1 ≤ j := by
      have hj' : 0 < (j : ℝ) / population n := (ht.trans htc).trans hn.1
      by_contra! h
      simp [show j = 0 by omega] at hj'
    intro P hP
    have hg : 0 ≤ History.gap z L δ n j P :=
      le_of_not_gt fun h => hP ⟨j,hj,le_rfl,h⟩
    exact ⟨j,le_rfl,(neg_le_sub_iff_le_add.mpr (by linarith [hm hn.1.le])).trans
      (le_abs_self _)⟩
  have consistent {ε : ℝ} (hε : 0 < ε) : Slice.Small π μ z F
      (fun n => {P | ε ≤ |(History.index z L δ n P : ℝ) / population n - t|}) := by
    obtain ⟨b,htb,hb'⟩ := exists_between (lt_add_of_pos_right t hε)
    let c := max 0 (t-ε)
    have hc : c < t := max_lt ht (sub_lt_self _ hε)
    refine small_subset ((miss htb).union (hgap (ht.trans htb).le
      (hl c (le_max_left _ _) hc))) (.of_forall fun n P hP => ?_)
    by_cases h : P ∈ Slice.missed z L δ b n
    · exact .inl h
    obtain ⟨j,hj,hjb,hg⟩ := not_not.mp h
    let k := History.index z L δ n P
    obtain ⟨_,spec,early⟩ := History.first z L δ n P
    have hk : History.gap z L δ n k P < 0 := (spec ⟨j,hj,hg⟩).2
    have hkj : k ≤ j := le_of_not_gt fun hlt => hg.not_ge (early j hj hlt)
    have hN : 0 < population n := by unfold population; positivity
    have hkb : (k : ℝ) / population n ≤ b := by
      rw [div_le_iff₀ hN,mul_comm]
      exact (Nat.cast_le.mpr (hkj.trans hjb)).trans (Nat.floor_le
        (mul_nonneg hN.le (ht.trans htb).le))
    have hkc : (k : ℝ) / population n ≤ c := by
      refine le_trans ?_ (le_max_right _ _)
      change ε ≤ |(k : ℝ) / population n - t| at hP
      rcases le_abs.mp hP with h'|h' <;> linarith
    refine .inr ⟨k,hkj.trans hjb,?_⟩
    exact le_trans (by linarith [hm hkc]) (neg_le_abs _)
  refine ⟨hp,t,⟨ht,he,hl,hr,fun n => (History.measurable_index hz hL δ n).comp
    (Pool.measurable_directHistory hz hF n),?_,fun _ hε => small_prob (consistent hε)⟩,
    fun {_} => miss,fun {_} => consistent⟩
  have hmiss : Slice.Small π μ z F (fun n => {P | History.index z L δ n P = 0}) := by
    refine small_subset (miss (lt_add_one t)) (.of_forall fun n P hP => ?_)
    rintro ⟨j,hj,_,hg⟩
    exact (History.first z L δ n P).1.mp hP ⟨j,hj,hg⟩
  exact small_prob hmiss

end ParticleReview.Growing
