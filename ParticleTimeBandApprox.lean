module

public import ParticleTimeBandWindow
public import ParticleTimeBandPeak
public import ParticleTimeBandMark
public import ParticleTimeBandSmall
public import ParticleTimeBandScale
public import ParticleBandNear

/-! # Approximation of the exponential time gap by finitely many strict cuts

Fix the number of steps before taking the population limit. The lower
margin of the window keeps every earlier deletion off the support of
the step mark. Its upper margin permits truncation of the residual mark
without changing the live mean. The residual is centred at the exact
fluid rank throughout.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private theorem time_band_truncate {p c B a η : ℝ} {m : ℕ} (hB : 0 < B)
    (hpeak : ∀ y : Point d, M.mass y < (1 + η) * a →
      |(M.likelihood y - M.likelihoodMass a) / a^p - timeBandStep p c m (M.mass y / a)| ≤ B) :
    ∃ h : Point d → ℝ, Measurable h ∧ (∀ y, |h y| ≤ B) ∧
      ∀ y, M.mass y < (1 + η) * a →
        h y = (M.likelihood y - M.likelihoodMass a) / a^p - timeBandMark M p c m a y := by
  let f := fun y => (M.likelihood y - M.likelihoodMass a) / a^p - timeBandMark M p c m a y
  have hl : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hf : Measurable f :=
    ((hl.sub_const _).div_const _).sub (timeBandMark_measurable M p c m a)
  refine ⟨cutTest M ((1 + η) * a) f,
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const,
    ?_,fun _ hy => ite_eq_left hy⟩
  intro y
  unfold cutTest
  split
  · exact hpeak y ‹_›
  · exact (abs_zero.trans_le hB.le)

variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd hbig ht

/-- The exponential gap at the exact crossing can be approximated by the
finite weighted strict deficits and the normalized remainder on the same
stream. The evidence coefficient retains its row dependence. -/
theorem time_band_approx {p c : ℝ} (hp : 0 < p) (hc : 0 < c) (hpk : MeshPeak M p c) :
    BandNear M
      (fun _ n ω => M.likelihoodMass (r (t n)) * timeBandScale p (r (t n)) n *
        (Real.exp (t n - firstHitTime M (δ n) n ω) - 1))
      (fun m n ω => (∑ i : Fin m, timeBandStepWeight c m i *
        bandDeficit M δ t n ω (timeBandStepLevel p m i * r (t n))) +
        timeBandCoeff p (r (t n)) (δ n) *
          (Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))) := by
  intro ε he
  obtain ⟨B,hB,hsmall⟩ := time_band_small M hδ hd hbig ht (half_pos he)
  have hdec : Tendsto (fun m : ℕ => (3 + c) / ((m:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [hdec.eventually_le_const hB] with m hm
  obtain ⟨l,hl,hsupp⟩ := timeBandMark_support M hp c m
  obtain ⟨η,hη,hpeak⟩ := time_band_peak M hp hc hpk (band_rank_zero M hδ hd ht)
    (fun _ => exp_pos _) m
  have hw := time_band_window M hδ hd hbig ht hl.2 hη
  filter_upwards [hw.eventually_le_const (half_pos he),hpeak,hsmall] with n hn hpn hsn
  have hr : 0 < r (t n) := exp_pos _
  obtain ⟨h,hmeas,hbound,hform⟩ := time_band_truncate M (p := p) (c := c) (m := m)
    (a := r (t n)) (η := η) hB (fun y hy => (hpn y hy).trans hm)
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hn (hsn h hmeas hbound)).trans_eq (add_halves ε)))
  intro ω hω
  by_cases hq : currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) ∈
      Ioo (l * r (t n)) ((1 + η) * r (t n))
  · right
    have hres := time_band_residual M (δ := δ) (t := t) (n := n) (ω := ω) (p := p)
      (hδ n) (ht n) (timeBandMark_integrable M p c m (r (t n)))
      (fun y hy => hsupp _ hr y (hq.1.le.trans hy))
      (fun _ hy => timeBandMark_eq_zero M hp c m hr hy)
      (fun y hy => hform y (hy.trans_lt hq.2))
      (fun y hy => hform y (hy.trans_le (le_mul_of_one_le_left hr.le
        (le_add_of_nonneg_right hη.le)))) hbound
    have heq := time_band_scale M δ t p n ω hres.1
    rw [neg_sub,timeBandMark_deficit M c m δ t n ω (ht n).1 hp] at heq
    simp only [mem_ofPred_eq] at hω ⊢
    rw [heq,sub_right_comm,sub_self,zero_sub,abs_neg] at hω
    exact (half_lt_self he).le.trans hω
  · exact .inl hq

end ParticleReview.Shrinking
