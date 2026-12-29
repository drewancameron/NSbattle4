module

public import ParticleLateStopFluid
public import ParticleLateStopPeak
public import ParticleLateStopWindow
import all ParticleLateStopRate

/-! # Negligibility of the live-mean correction from a small-cut rate

Use a cut whose mass A balances the deterministic crossing with the
error of the assigned mass. The oscillation costs A^(1−γ−θ) and the
marked error costs D A^γ. After weighting by at most A^θ the product
costs D A. This also covers equality
between the required and the available likelihood exponents.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private theorem crossing_le_twice (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    ∀ᶠ n in atTop, r (t n) ≤ 2 * (δ n / (1+δ n)) := by
  have ht' := centre_atTop M hδ hd (fun n => (ht n).1)
    (fun n => (likelihood_gap_eq M _ _).mpr (ht n).2)
  have hm : Tendsto (fun n => fluidLiveMean M (t n) M.likelihood) atTop (𝓝 1) :=
    (remainder_div_mass M).comp ht'
  have hZ : M.evidence ≤ 1 := (integral_mono M.integrable_likelihood
    (integrable_const (1:ℝ)) M.likelihood_le_one).trans_eq (by simp)
  filter_upwards [hm.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with n hn
  have hp := hδ n
  have hr : 0 < r (t n) := Real.exp_pos _
  have ha := crossing_fraction M hp (ht n).2
  linarith only [mul_le_mul_of_nonneg_left hZ (show 0 ≤ δ n / (1+δ n) by positivity),
    mul_le_mul_of_nonneg_left hn.le hr.le,ha]

theorem shrinking_fluid_gap_scaled {γ θ : ℝ} (hg : 0 ≤ γ) (hγ : γ < 1)
    (hs : SmallCutRate M γ) (hθ : 0 ≤ θ) (hm : θ = 0 ∨ γ < 1/2)
    (hp : 0 < 1-γ-θ) (hdim : 1-γ-θ ≤ peakExponent M)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ (max (δ n) (1 / population n))^θ *
      (Real.sqrt (population n) *
      |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|)}) atTop (𝓝 0) := by
  let E := fun n => {ω | ε ≤ (max (δ n) (1 / population n))^θ *
    (Real.sqrt (population n) *
    |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|)}
  obtain ⟨c,hc,hpeak⟩ := peak_oscillation_power M hdim
  suffices h : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n)) atTop (𝓝 0) by
    have hh := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at hh
    exact hh.congr fun _ => ofReal_measureReal
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg,?_⟩
  intro η hη
  let D := ε / (68 * c)
  have hD : 0 < D := by unfold D; positivity
  let b := fun n => δ n / (1+δ n)
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [zero_div] using! hd.div (hd.const_add 1) (by norm_num)
  have hbn (n) : 0 < b n := div_pos (hδ n) (add_pos one_pos (hδ n))
  obtain ⟨A,hA,hsmall,hw⟩ := stop_cut_window hbn hb hg hγ hD
  have hA' : Tendsto A atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hA,Eventually.of_forall fun n => (hw n).1⟩
  have hB : Tendsto (fun n => c * (A n)^(1-γ-θ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (stop_rpow_zero hA hp).const_mul c
  have hη' : 0 < η/5 := by positivity
  have hmesh := Eventually.of_forall (f := atTop) fun n => And.intro (hw n).1 (hw n).2.2.1
  have htiny := hs hA hD hη' hmesh
  have hwt : ∀ᶠ n in atTop, (max (δ n) (1 / population n))^θ ≤ (A n)^θ := by
    rcases hm with rfl|hγ'
    · simp
    filter_upwards [stop_mesh hA hγ' hD hmesh,hd.eventually_lt_const one_pos] with n hn hlt
    have hδ' := hδ n
    have hb' : δ n ≤ 2 * b n := by
      unfold b
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith
    exact Real.rpow_le_rpow (hδ'.le.trans (le_max_left _ _))
      (max_le (hb'.trans (hw n).2.1) hn) hθ
  have hU n := mul_pos hD (Real.rpow_pos_of_pos (hw n).1 γ)
  filter_upwards [crossing_le_twice M hδ hd ht,hA.eventually_lt_const one_pos,
    hB.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),hA'.eventually hpeak,
    hwt,htiny,normalizedRemainder_scaled_tail M hδ hU hsmall hη']
    with n hn hAn hBn hcut hweight hsn hrem
  obtain ⟨hpos,hh,_,hb',hu⟩ := hw n
  have h1 : r (t n) ≤ A n := hn.trans hh
  have hB0 := mul_pos hc (Real.rpow_pos_of_pos hpos (1-γ-θ))
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans
    (gaussian_stop_fluid_bound M hδ ht n (hU n) ⟨hpos.le,hAn.le⟩ h1 hb'
      hB0 hBn.le hcut hsn hrem)) (by linarith only [hη])
  intro ω hω
  apply lt_of_mul_lt_mul_left _ (Real.rpow_nonneg hpos.le θ)
  have he : (A n)^θ * (17 * (c * (A n)^(1-γ-θ)) * (D * (A n)^γ)) =
      A n / 2 * (ε/2) := by
    calc
      _ = (17 * c * D) * ((A n)^θ * (A n)^(1-γ-θ) * (A n)^γ) := by ring
      _ = _ := by
        rw [← Real.rpow_add hpos,← Real.rpow_add hpos,
          show θ + (1-γ-θ) + γ = 1 by ring,Real.rpow_one]
        unfold D
        field_simp
        ring
  rw [he,mul_left_comm]
  have hle := (half_lt_self hε).trans_le (le_trans hω
    (mul_le_mul_of_nonneg_right hweight (by positivity)))
  exact (mul_lt_mul_of_pos_left hle (half_pos hpos)).trans_le
    (mul_le_mul_of_nonneg_right hu (by positivity))

theorem shrinking_fluid_gap_of_rate {γ : ℝ} (hg : 0 ≤ γ) (hγ : γ < 1)
    (hs : SmallCutRate M γ) (hdim : 1 - γ ≤ peakExponent M)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ Real.sqrt (population n) *
      |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|}) atTop (𝓝 0) := by
  simpa only [Real.rpow_zero,one_mul] using
    shrinking_fluid_gap_scaled M hg hγ hs le_rfl (Or.inl rfl)
      (by simpa only [sub_zero] using sub_pos.mpr hγ)
      (by simpa only [sub_zero] using hdim) hδ hd ht ε hε

theorem shrinking_fluid_gap (hdim : (d : ℝ) ≤ 2 * M.b)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ Real.sqrt (population n) *
      |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|}) atTop (𝓝 0) := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1 - 0 ≤ peakExponent M := by rw [sub_zero]; exact (one_le_div hd').mpr hdim
  exact shrinking_fluid_gap_of_rate M le_rfl zero_lt_one (smallCutRate_zero M) hp hδ hd ht ε hε

end ParticleReview.Shrinking
