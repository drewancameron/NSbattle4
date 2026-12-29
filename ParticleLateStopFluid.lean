module

public import ParticleLateStopControl
public import ParticleLateStopDeviation

/-! # Replacing the observed live likelihood by the crossing mean

The event number is always the actual, uncapped first strict hit. Only
the likelihood multiplier of the remaining weight is replaced.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

def fluidRemainder (δ t : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (1+δ n) * (remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) *
    fluidLiveMean M (t n) M.likelihood) / δ n

theorem measurable_fluidRemainder (δ t : ℕ → ℝ) (n : ℕ) :
    Measurable (fluidRemainder M δ t n) := by
  have hk := (measurable_of_countable (remainingWeight n)).comp
    (measurable_stopIndex M.toSamplerData n (δ n))
  exact ((hk.mul_const _).const_mul _).div_const _

theorem crossing_fraction {u e : ℝ} (he : 0 < e)
    (hc : remainderCentre M u = e * deadCentre M u) :
    r u * fluidLiveMean M u M.likelihood = e / (1+e) * M.evidence := by
  change r u * (remainderCentre M u / r u) = _
  rw [mul_div_cancel₀ _ (show r u ≠ 0 from (Real.exp_pos _).ne'),
    centre_identity M he ((likelihood_gap_eq M _ _).mpr hc),div_mul_eq_mul_div]

/-- On a row with target fraction b and root population R, take a cut of
mass A at least b + D/R containing the deterministic crossing cut. -/
theorem gaussian_stop_fluid_bound (hδ : ∀ n, 0 < δ n)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (n : ℕ) {A B D η : ℝ} (hD : 0 < D) (hA : A ∈ Icc (0:ℝ) 1) (ha : r (t n) ≤ A)
    (hb : δ n / (1 + δ n) + D / Real.sqrt (population n) ≤ A)
    (hB : 0 < B) (hB' : B ≤ 1/4) (h : ∀ x, M.mass x < A → 1-B ≤ M.likelihood x)
    (hs : SmallCutBound M n A D η)
    (hr : (runLaw M.toSamplerData n).real {ω |
      D ≤ δ n / (1+δ n) * Real.sqrt (population n) *
        |normalizedRemainder M δ n ω - M.evidence|} ≤ η) :
    (runLaw M.toSamplerData n).real {ω |
      17 * B * D < (2 * (δ n / (1+δ n)) + D / Real.sqrt (population n)) *
        (Real.sqrt (population n) * |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|)} ≤
      4 * η := by
  have hu := (ht n).1.le
  have hrt : r (t n) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)⟩
  obtain ⟨g,hg,bg,hz,he⟩ := peak_mark hu ha hB h
  have hf : Measurable (cutTest M (r (t n)) g) :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hg measurable_const
  have bf (x) : |cutTest M (r (t n)) g x| ≤ 1 := by unfold cutTest; split <;> simp [bg]
  have hfa (x) (hx : A ≤ M.mass x) : cutTest M (r (t n)) g x = 0 :=
    ite_eq_right (ha.trans hx).not_gt
  obtain ⟨E,hE,hgood⟩ := gaussian_stop_control M hδ n hrt ha hA hb hs hr hf bf hfa hz
  refine (measureReal_mono ?_).trans hE
  intro ω hω
  by_contra hbad
  obtain ⟨hq,hZ,hrank,htot⟩ := hgood ω hbad
  let b := δ n / (1+δ n)
  let k := stopIndex M.toSamplerData n ω (δ n)
  let v := remainingWeight n k
  let m := fluidLiveMean M (t n) M.likelihood
  let R := Real.sqrt (population n)
  let L := (RefreshSchedule.gaussian M).liveMean n ω k M.likelihood
  have hd := hδ n
  have hR : 0 < R := by unfold R population; positivity
  have hbf : 0 < b := by unfold b; positivity
  have hv : v ≤ b := by
    simpa only [v,k,b,index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex]
      using (weight_lt (.gaussian M) hd n ω).le
  have hm : 1/2 ≤ m := le_trans (by linarith only [hB']) (peak_mean_bound hu ha h).1
  have hx : b * normalizedRemainder M δ n ω = v * L := by
    unfold b normalizedRemainder v L k
    rw [liveRemainder,RefreshSchedule.gaussian_liveMean]
    change δ n / (1 + δ n) * ((1 + δ n) * (_ * liveMean _ _ _ _ M.likelihood) / δ n) = _
    field_simp
  have hy : b * fluidRemainder M δ t n ω = v * m := by
    unfold b fluidRemainder v m k
    field_simp
  obtain ⟨hl,hlive⟩ := peak_live_deviation (.gaussian M) hB bg he hq
  apply (not_lt.mpr (stop_deviation_algebra hbf (show 0 < v from Real.exp_pos _)
    hv hm hR hD hB hB' (crossing_fraction M hd (ht n).2) hx hy hZ hl ?_)) hω
  apply (mul_le_mul_of_nonneg_left hlive hR.le).trans
  rw [mul_left_comm R B, mul_add R, mul_add R]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hrank le_rfl) htot) hB.le

end ParticleReview.Shrinking
