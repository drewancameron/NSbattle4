module

public import ParticleLateStopGap
import all ParticleLateStopGap

/-! # Endpoint control of the likelihood correction at a strict stop

Use the mass window with exponent one half and a fixed probability budget.
Enlarging the constant in that window absorbs the population mesh term.
The likelihood oscillation contributes a power p of the window mass, leaving
a factor of order mass to the power 1/2 − p in the normalization. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- A single error bound for each deterministic unit mark supported on the cut. -/
def EndpointSmallCut : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ᶠ n in atTop, ∀ a ∈ Ioc (0:ℝ) b,
    SmallCutBound M n a (B * (sqrt a + 1 / sqrt (population n))) η

private theorem endpoint_mesh (n : ℕ) {A B : ℝ} (hB : 0 < B)
    (h : 2*(2*B+1) ≤ sqrt (population n) * A^(1-(1:ℝ)/2)) :
    1 / population n ≤ A ∧
      B * (sqrt A + 1 / sqrt (population n)) ≤ (2*B+1) * A^((1:ℝ)/2) := by
  have hN : 0 < population n := by unfold population; positivity
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,← sqrt_eq_rpow] at h
  have he : 1 ≤ sqrt (population n) * sqrt A := by linarith only [hB,h]
  have hl := (div_le_iff₀' (sqrt_pos.mpr hN)).mpr he
  rw [← sqrt_mul hN.le,one_le_sqrt] at he
  refine ⟨(div_le_iff₀' hN).mpr he,?_⟩
  rw [← sqrt_eq_rpow]
  linarith only [mul_le_mul_of_nonneg_left hl hB.le,sqrt_nonneg A]

theorem shrinking_fluid_endpoint_of_bound (hs : EndpointSmallCut M)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (hdim : p ≤ peakExponent M)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      L ≤ (max (δ n) (1 / population n))^(1/2-p) * sqrt (population n) *
        |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|} ≤ η := by
  obtain ⟨c,hc,hpeak⟩ := peak_oscillation_power M hdim
  have hη' : 0 < η/4 := by positivity
  obtain ⟨B,b₀,hB,hb₀,htiny⟩ := hs _ hη'
  let D := 2*B+1
  have hD : 0 < D := by unfold D; positivity
  let b := fun n => δ n / (1+δ n)
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [zero_div] using! hd.div (hd.const_add 1) (by norm_num)
  have hbn (n) : 0 < b n := div_pos (hδ n) (add_pos one_pos (hδ n))
  obtain ⟨A,hA,hsmall,hw⟩ := stop_cut_window hbn hb (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) hD
  have hA' : Tendsto A atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hA,Eventually.of_forall fun n => (hw n).1⟩
  have hC : Tendsto (fun n => c * (A n)^p) atTop (𝓝 0) := by
    simpa only [mul_zero] using (stop_rpow_zero hA hp).const_mul c
  have hU n := mul_pos hD (Real.rpow_pos_of_pos (hw n).1 (1/2))
  refine ⟨68*c*D,by positivity,?_⟩
  filter_upwards [crossing_le_twice M hδ hd ht,hA.eventually_lt_const one_pos,
    hC.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),hA'.eventually hpeak,
    hd.eventually_lt_const one_pos,hA.eventually_lt_const hb₀,htiny,
    normalizedRemainder_scaled_tail M hδ hU hsmall hη']
    with n hn hAn hCn hcut hlt ha₀ hsn hrem
  obtain ⟨hpos,hh,hmesh,hb',hu⟩ := hw n
  obtain ⟨hf,hle⟩ := endpoint_mesh n hB hmesh
  have hδ' := hδ n
  have hweight : (max (δ n) (1 / population n))^(1/2-p) ≤ (A n)^(1/2-p) := by
    have hδb : δ n ≤ 2 * b n := by
      unfold b
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith
    exact rpow_le_rpow (hδ'.le.trans (le_max_left _ _))
      (max_le (hδb.trans hh) hf) (sub_nonneg.mpr hp')
  have hs' : SmallCutBound M n (A n) (D * (A n)^((1:ℝ)/2)) (η/4) := by
    intro f hf bf hfa
    refine (measureReal_mono ?_).trans (hsn _ ⟨hpos,ha₀.le⟩ hf bf hfa)
    rintro ω ⟨j,hj⟩
    exact ⟨j,hle.trans hj⟩
  have h1 : r (t n) ≤ A n := hn.trans hh
  have hC0 := mul_pos hc (Real.rpow_pos_of_pos hpos p)
  refine (measureReal_mono ?_).trans ((gaussian_stop_fluid_bound M hδ ht n
    (hU n) ⟨hpos.le,hAn.le⟩ h1 hb' hC0 hCn.le hcut hs' hrem).trans_eq (by ring))
  intro ω hω
  apply lt_of_mul_lt_mul_left _ (rpow_nonneg hpos.le (1/2-p))
  have he : (A n)^(1/2-p) * (17 * (c * (A n)^p) * (D * (A n)^((1:ℝ)/2))) =
      A n / 2 * (34*c*D) := by
    calc
      _ = (17 * c * D) * ((A n)^(1/2-p) * (A n)^p * (A n)^((1:ℝ)/2)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hpos,← Real.rpow_add hpos,
          show (1:ℝ)/2-p+p+1/2 = 1 by ring,Real.rpow_one]
        ring
  rw [he,mul_left_comm ((A n)^(1/2-p))]
  simp only [mem_ofPred_eq,mul_assoc] at hω
  have hlt' : 34*c*D < 68*(c*D) := by linarith only [mul_pos hc hD]
  have hbound := hlt'.trans_le (le_trans hω
    (mul_le_mul_of_nonneg_right hweight (by positivity)))
  exact (mul_lt_mul_of_pos_left hbound (half_pos hpos)).trans_le
    (mul_le_mul_of_nonneg_right hu (by positivity))

end ParticleReview.Shrinking
