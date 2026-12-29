module

public import ParticleModeratePeakAssembly
public import ParticleLateStopControl

/-! # Uniform probability scale for strict inner cuts

Select the intermediate volume as a large constant times the sum of
the square root of the cut mass and the inverse square root of population.
This makes the two exceptional costs small uniformly over the cut. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking.Peak
variable {d : ℕ}

private theorem intermediate_volume (n : ℕ) {a L : ℝ} (ha : 0 < a) (hL : 1 ≤ L) :
    let η := L * (sqrt a + 1 / sqrt (population n))
    a ≤ η^2 ∧ 1 / population n ≤ η^2 ∧
      (a + 1 / population n) / η^2 + 1 / (sqrt (population n) * η) ≤ 2 / L := by
  let w := sqrt a + 1 / sqrt (population n)
  intro η
  have hN : 0 < population n := by unfold population; positivity
  have hL' := zero_lt_one.trans_le hL
  have hw : 0 < w := by unfold w; positivity
  have hη : 0 < η := mul_pos hL' hw
  have hw' : a + 1 / population n ≤ w^2 := by
    unfold w
    rw [add_sq,div_pow,one_pow,sq_sqrt ha.le,sq_sqrt hN.le]
    linarith only [show 0 ≤ 2*sqrt a*(1/sqrt (population n)) by positivity]
  have hle : L*(a + 1 / population n) ≤ η^2 := by
    change _ ≤ (L*w)^2
    rw [mul_pow]
    exact mul_le_mul (by nlinarith only [hL]) hw' (by positivity) (sq_nonneg _)
  have ht := (le_mul_of_one_le_left (by positivity) hL).trans hle
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans ht,
    (le_add_of_nonneg_left ha.le).trans ht,?_⟩
  have h₁ : (a + 1 / population n) / η^2 ≤ 1 / L := by
    rw [div_le_div_iff₀ (by positivity) hL',one_mul,mul_comm]
    exact hle
  have h₂ : 1 / (sqrt (population n) * η) ≤ 1 / L := by
    apply one_div_le_one_div_of_le hL'
    change L ≤ sqrt (population n) * (L * w)
    rw [mul_left_comm]
    apply le_mul_of_one_le_right hL'.le
    exact (div_le_iff₀' (sqrt_pos.mpr hN)).mp (le_add_of_nonneg_left (sqrt_nonneg a))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem endpoint (M : Model d) (hprefix : ∀ l, PrefixBound M l) (ε : ℝ) (hε : 0 < ε) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ᶠ n in atTop, ∀ a ∈ Ioc (0:ℝ) b,
      SmallCutBound M n a (B * (sqrt a + 1 / sqrt (population n))) ε := by
  obtain ⟨C,b,hC,hb,h⟩ := estimate M hprefix
  let L := max 1 (4*C/ε)
  have hL : 1 ≤ L := le_max_left ..
  have hL' := zero_lt_one.trans_le hL
  have hcost : C * (2 / L) ≤ ε / 2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ hL' two_pos]
    linarith only [(div_le_iff₀ hε).mp (show 4*C/ε ≤ L from le_max_right ..)]
  let D := b / (2*L)
  have hD : 0 < D := by unfold D; positivity
  let B := 2*C*L/ε
  have hB : 0 < B := by unfold B; positivity
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨B,D^2,hB,by positivity,?_⟩
  filter_upwards [((tendsto_sqrt_atTop.comp hN).const_div_atTop 1).eventually_lt_const hD]
    with n hn
  rintro a ⟨ha,ha'⟩
  let w := sqrt a + 1 / sqrt (population n)
  have hw : 0 < w := by unfold w population; positivity
  have he : L*w ≤ b := by
    rw [← le_div_iff₀' hL']
    exact (add_le_add (sqrt_le_iff.mpr ⟨hD.le,ha'⟩) hn.le).trans_eq
      (by unfold D; ring)
  obtain ⟨haη,hNη,hex⟩ := intermediate_volume n ha hL
  obtain ⟨E,hE,hc⟩ := h n ha haη (mul_pos hL' hw) he hNη
  have he' := hE.trans ((mul_le_mul_of_nonneg_left hex hC.le).trans hcost)
  intro f hf bf hs
  obtain ⟨U,hU,hbU,hu⟩ := hc hf bf hs
  have hcap : L2Cap (runLaw M.toSamplerData n) U (C * (L*w)) :=
    ⟨U,hU,hbU,fun _ => le_rfl⟩
  have hp := Small.cap_exception hcap (mul_pos hB hw)
  rw [show C*(L*w)/(B*w) = ε/2 by unfold B; field_simp] at hp
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add he' hp).trans_eq (add_halves ε)))
  rintro ω ⟨k,hk⟩
  by_cases hω : ω ∈ E
  · exact Or.inr (hk.trans (hu ω hω k))
  · exact Or.inl hω

end ParticleReview.Shrinking.Peak
