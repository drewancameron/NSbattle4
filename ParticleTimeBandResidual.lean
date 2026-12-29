module

public import ParticleLateLive
public import ParticleLateCriticalRegion
public import ParticleLateStopRemainder
public import ParticleShrinkingCentre

/-! # Deterministic marked comparison at the strict hit

Write the likelihood on the live cloud and below the exact cut as
ℓ + w (g + h), where g vanishes at and above both the observed maximum
and the cut. The assigned live remainder minus the fluid remainder is
then ℓ (v - a) plus w times the centred completed total of g and a
residual R. The residual is controlled by the centred completed total of
the cut residual and the two weight discrepancies. All statements hold
on every stream and count every tied label.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

section Schedule
variable {S : RefreshSchedule M} {n k : ℕ} {ω : Noise M.toSamplerData n}
  {g h : Point d → ℝ} {a c w B : ℝ}

private theorem liveMean_div (S : RefreshSchedule M) (n k : ℕ) (ω : Noise M.toSamplerData n)
    (f : Point d → ℝ) (B : ℝ) :
    S.liveMean n ω k (fun x => f x / B) = S.liveMean n ω k f / B := by
  simp only [RefreshSchedule.liveMean, ← Finset.sum_div]
  exact div_right_comm _ _ _

private theorem gridTotal_div (S : RefreshSchedule M) (n k : ℕ) (ω : Noise M.toSamplerData n)
    (f : Point d → ℝ) (B : ℝ) :
    gridTotal S (fun x => f x / B) n ω k = gridTotal S f n ω k / B := by
  simp only [gridTotal, liveMean_div, add_div, Finset.sum_div, mul_div_assoc]

/-- The live comparison for a mark bounded by B. The mark need not be measurable. -/
theorem live_cut_total_scaled (S : RefreshSchedule M) (bh : ∀ x, |h x| ≤ B)
    (n k : ℕ) (ω : Noise M.toSamplerData n) (a : ℝ) :
    |remainingWeight n k * S.liveMean n ω k h - gridTotal S (cutTest M a h) n ω k| ≤
      B * |gridTotal S (rankMark M a) n ω k - remainingWeight n k| := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (bh 0)
  rcases hB0.eq_or_lt with hB | hB
  · have hz : h = fun _ => 0 := funext fun x =>
      abs_eq_zero.mp (le_antisymm ((bh x).trans_eq hB.symm) (abs_nonneg _))
    subst hz
    simp [gridTotal, RefreshSchedule.liveMean, cutTest, ← hB]
  · have hc : cutTest M a (fun x => h x / B) = fun x => cutTest M a h x / B := by
      funext x
      unfold cutTest
      split <;> simp
    have h1 := live_cut_total_le S (f := fun x => h x / B)
      (fun x => by rw [abs_div, abs_of_pos hB]; exact (div_le_one hB).mpr (bh x)) n k ω a
    rw [hc, gridTotal_div, liveMean_div, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hB,
      div_le_iff₀' hB] at h1
    exact h1

/-- The live remainder against the fluid remainder on the cut a. The
constant c and the nonzero scale w are arbitrary. -/
theorem marked_residual_identity (S : RefreshSchedule M) (ha : a ∈ Icc (0:ℝ) 1) (hw : w ≠ 0)
    (hg : Integrable g M.prior)
    (hq : ∀ x, S.currentMass n ω k ≤ M.mass x → g x = 0)
    (hr : ∀ x, a ≤ M.mass x → g x = 0)
    (hlive : ∀ x, M.mass x ≤ S.currentMass n ω k → h x = (M.likelihood x - c) / w - g x)
    (hcut : ∀ x, M.mass x < a → h x = (M.likelihood x - c) / w - g x) :
    remainingWeight n k * S.liveMean n ω k M.likelihood -
        ∫ x, cutTest M a M.likelihood x ∂M.prior =
      c * (remainingWeight n k - a) + w * (gridTotal S g n ω k - ∫ x, g x ∂M.prior +
        (remainingWeight n k * S.liveMean n ω k h - ∫ x, cutTest M a h x ∂M.prior)) := by
  have hs : MeasurableSet {x | M.mass x < a} :=
    measurableSet_lt M.measurable_mass measurable_const
  have hcL : Integrable (cutTest M a M.likelihood) M.prior :=
    (M.integrable_likelihood.indicator hs :
      Integrable ({x | M.mass x < a}.indicator M.likelihood) M.prior)
  have hcR : Integrable (rankMark M a) M.prior :=
    ((integrable_const (1:ℝ)).indicator hs :
      Integrable ({x | M.mass x < a}.indicator fun _ => (1:ℝ)) M.prior)
  have hcB : Integrable (fun x => c * rankMark M a x) M.prior := hcR.const_mul c
  have hcA : Integrable (fun x => (cutTest M a M.likelihood x - c * rankMark M a x) / w)
      M.prior := (hcL.sub hcB).div_const w
  have heq (x : Point d) : cutTest M a h x =
      (cutTest M a M.likelihood x - c * rankMark M a x) / w - g x := by
    unfold rankMark cutTest
    split_ifs with hx
    · rw [hcut x hx, mul_one]
    · rw [hr x (not_lt.mp hx)]
      simp
  have hI : (∫ x, cutTest M a h x ∂M.prior) =
      ((∫ x, cutTest M a M.likelihood x ∂M.prior) - c * a) / w - ∫ x, g x ∂M.prior := by
    simp only [heq]
    rw [integral_sub hcA hg, integral_div, integral_sub hcL hcB, integral_const_mul,
      integral_rankMark M ha]
  have hx (i : Label n) : M.likelihood (S.live n ω k i) =
      c + w * (g (S.live n ω k i) + h (S.live n ω k i)) := by
    have e := div_mul_cancel₀ (M.likelihood (S.live n ω k i) - c) hw
    rw [hlive _ (S.mass_live_le_currentMass n ω k i)]
    linear_combination -e
  have hL : S.liveMean n ω k M.likelihood =
      c + w * (S.liveMean n ω k g + S.liveMean n ω k h) := by
    have hN : (n:ℝ) + 2 ≠ 0 := by positivity
    simp only [RefreshSchedule.liveMean, hx, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Label, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have e := div_mul_cancel₀ ((∫ x, cutTest M a M.likelihood x ∂M.prior) - c * a) hw
  rw [hI, hL, (Small.before_cut le_rfl hq).1]
  linear_combination e

/-- The residual against its centred completed total on the cut and the
two weight discrepancies. -/
theorem marked_residual_bound (S : RefreshSchedule M) (bh : ∀ x, |h x| ≤ B)
    (n k : ℕ) (ω : Noise M.toSamplerData n) (a : ℝ) :
    |remainingWeight n k * S.liveMean n ω k h - ∫ x, cutTest M a h x ∂M.prior| ≤
      |gridTotal S (cutTest M a h) n ω k - ∫ x, cutTest M a h x ∂M.prior| +
        B * (|gridTotal S (rankMark M a) n ω k - a| + |remainingWeight n k - a|) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (bh 0)
  have h1 := live_cut_total_scaled S bh n k ω a
  have h2 := abs_sub_le (gridTotal S (rankMark M a) n ω k) a (remainingWeight n k)
  have h3 := abs_sub_le (remainingWeight n k * S.liveMean n ω k h)
    (gridTotal S (cutTest M a h) n ω k) (∫ x, cutTest M a h x ∂M.prior)
  rw [abs_sub_comm a] at h2
  linarith only [h1, h3, mul_le_mul_of_nonneg_left h2 hB]

end Schedule

section Gaussian
variable (M) (δ t : ℕ → ℝ) (n : ℕ)

/-- The assigned live contribution of a mark at the first strict hit on the
original Gaussian row, minus its prior integral below the exact crossing. -/
def timeBandResidual (h : Point d → ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) *
      liveMean M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) h -
    ∫ x, cutTest M (r (t n)) h x ∂M.prior

variable {δ t n} {ω : Noise M.toSamplerData n} {g h : Point d → ℝ} {p B : ℝ}

/-- At the first strict uncapped hit K and the exact fluid crossing r,
with β = δ/(1+δ), X the normalized remainder and Z the evidence,
β(X-Z) = ℓ(r)(v-r) + r^p (T_K(g) - π g + R). The mark g vanishes on ranks
at or above the observed maximum and at or above r. The residual h is
specified only on live ranks and strictly below r. -/
theorem time_band_residual (hδ : 0 < δ n)
    (ht : 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hg : Integrable g M.prior)
    (hq : ∀ x, currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) ≤ M.mass x → g x = 0)
    (hr : ∀ x, r (t n) ≤ M.mass x → g x = 0)
    (hlive : ∀ x, M.mass x ≤ currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) →
      h x = (M.likelihood x - M.likelihoodMass (r (t n))) / (r (t n))^p - g x)
    (hcut : ∀ x, M.mass x < r (t n) →
      h x = (M.likelihood x - M.likelihoodMass (r (t n))) / (r (t n))^p - g x)
    (bh : ∀ x, |h x| ≤ B) :
    let K := stopIndex M.toSamplerData n ω (δ n)
    let v := remainingWeight n K
    let R := timeBandResidual M δ t n h ω
    δ n / (1 + δ n) * (normalizedRemainder M δ n ω - M.evidence) =
        M.likelihoodMass (r (t n)) * (v - r (t n)) + (r (t n))^p *
          (gridTotal (.gaussian M) g n ω K - ∫ x, g x ∂M.prior + R) ∧
      |R| ≤ |gridTotal (.gaussian M) (cutTest M (r (t n)) h) n ω K -
            ∫ x, cutTest M (r (t n)) h x ∂M.prior| +
          B * (|gridTotal (.gaussian M) (rankMark M (r (t n))) n ω K - r (t n)| +
            |v - r (t n)|) := by
  intro K v R
  have hR0 : 0 < r (t n) := Real.exp_pos _
  have ha : r (t n) ∈ Icc (0:ℝ) 1 :=
    ⟨hR0.le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)⟩
  have hw : (r (t n))^p ≠ 0 := (Real.rpow_pos_of_pos hR0 p).ne'
  rw [← RefreshSchedule.gaussian_currentMass] at hq hlive
  have hid := marked_residual_identity (.gaussian M) (k := K) (ω := ω) ha hw hg hq hr hlive hcut
  have hbd := marked_residual_bound (.gaussian M) bh n K ω (r (t n))
  simp only [RefreshSchedule.gaussian_liveMean] at hid hbd
  have hc := centre_identity M hδ ((likelihood_gap_eq M _ _).mpr ht.2)
  have hX : δ n / (1 + δ n) * normalizedRemainder M δ n ω =
      v * liveMean M.toSamplerData n ω K M.likelihood := by
    have h1 : (1:ℝ) + δ n ≠ 0 := (add_pos zero_lt_one hδ).ne'
    have h2 : δ n ≠ 0 := hδ.ne'
    have e (y : ℝ) : δ n / (1 + δ n) * ((1 + δ n) * y / δ n) = y := by
      field_simp
    rw [normalizedRemainder, ← RefreshSchedule.gaussian_liveRemainder,
      RefreshSchedule.liveRemainder, RefreshSchedule.gaussian_liveMean]
    exact e _
  refine ⟨?_, hbd⟩
  rw [mul_sub, hX, show δ n / (1 + δ n) * M.evidence = remainderCentre M (t n) by
    rw [hc]; ring]
  exact hid

end Gaussian

end ParticleReview.Shrinking
