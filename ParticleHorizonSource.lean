module

public import RefreshSourceBound

/-! # Horizon dependence of the scheduled source bounds

The two concentration constants entering the localized source estimate
are controlled by the same exponential, uniformly in the moment order.
The prefactors may depend on that order. The estimate includes the final
partial cell and the historical bin error for the whole tied shell. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d m : ℕ} {M : Model d}

/-- Growth rate from historical concentration, with one unit to absorb
the linear length of the observation window. -/
def sourceExponent (M : Model d) : ℝ := 4 * (2:ℝ)^M.T + 1

theorem sourceExponent_pos (M : Model d) : 0 < sourceExponent M := by
  unfold sourceExponent
  positivity

private theorem history_factor (M : Model d) (H : ℝ) :
    historyConcentrationConstant M H * exp H =
      exp (2 * (2:ℝ)^M.T) * exp (sourceExponent M * H) := by
  unfold historyConcentrationConstant sourceExponent
  rw [← exp_add, ← exp_add]
  ring_nf

private theorem history_one (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    1 ≤ historyConcentrationConstant M H := by
  unfold historyConcentrationConstant
  exact Real.one_le_exp_iff.mpr (by positivity)

private theorem concentration_le {K x : ℝ} (hK : 1 ≤ K) (hx : 0 ≤ x) :
    max (sqrt (2 * (1 + 2 * (K*x)))) (sqrt (2 * (K*x)) + 4) + K*(1+x) + 1 ≤
      7 * (K*(1+x)) := by
  have hq := mul_nonneg (zero_le_one.trans hK) hx
  have h₁ : sqrt (2 * (1 + 2 * (K*x))) ≤ 2 + 2 * (K*x) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [hq, sq_nonneg (K*x)]⟩
  have h₂ : sqrt (2 * (K*x)) ≤ 1 + K*x := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [sq_nonneg (K*x)]⟩
  have ht : max (sqrt (2 * (1 + 2 * (K*x)))) (sqrt (2 * (K*x)) + 4) ≤
      5 + 2 * (K*x) := max_le (by linarith only [h₁]) (by linarith only [h₂,hq])
  linarith only [ht,hK,hq]

/-- One exponential rate works for all radii and entropy bounds in the
localized source theorem. In particular the rate is independent of p. -/
theorem localizedSource_horizon (M : Model d) (p : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    localizedSourceConstant M H p ≤
      700 * ((p:ℝ)+6) * (1 + 2 * (2:ℝ)^M.T) * exp (2 * (2:ℝ)^M.T) *
        exp (sourceExponent M * H) := by
  let c := (2:ℝ)^M.T
  let K := historyConcentrationConstant M H
  let x := (2*H+1)*c
  have hc : 0 ≤ c := by unfold c; positivity
  have hK : 1 ≤ K := history_one M hH
  have hx : 0 ≤ x := by unfold x; positivity
  have hlin : 1 + x ≤ (1 + 2*c)*exp H := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp H) (by positivity))
    unfold x
    linarith only [hc,hH]
  have hprod : K*(1+x) ≤ (1+2*c)*exp (2*c) * exp (sourceExponent M * H) := by
    apply (mul_le_mul_of_nonneg_left hlin (zero_le_one.trans hK)).trans_eq
    rw [mul_left_comm, history_factor, mul_assoc]
  unfold localizedSourceConstant localizedChainConstant sourceConcentrationConstant
  rw [mul_assoc (historyConcentrationConstant M H) (2*H+1) _]
  apply (mul_le_mul_of_nonneg_left (concentration_le hK hx) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 7)) (by positivity)).trans_eq
  unfold c
  ring

/-- The same exponent absorbs the historical shell term and interpolation
error over the full interval. -/
theorem historicalBin_horizon (M : Model d) (p : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    H * (historicalBinMomentBound M H p + 3/sqrt 2) ≤
      (((2+(p:ℝ))/sqrt 2 + 2/exp 1) + 3/sqrt 2) * exp (2 * (2:ℝ)^M.T) *
        exp (sourceExponent M * H) := by
  let K := historyConcentrationConstant M H
  let B := (2+(p:ℝ))/sqrt 2 + 2/exp 1
  have hK : 1 ≤ K := history_one M hH
  have hB : 0 ≤ B := by unfold B; positivity
  have hH' : H ≤ exp H := by linarith [add_one_le_exp H]
  have hb : K*B + 3/sqrt 2 ≤ K*(B + 3/sqrt 2) := by
    rw [mul_add K B (3/sqrt 2)]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hK)
  have hK' := zero_le_one.trans hK
  apply (mul_le_mul hH' hb (by positivity) (exp_pos H).le).trans_eq
  rw [mul_assoc (B + 3/sqrt 2), ← history_factor]
  change exp H * (K * (B + _)) = (B + _) * (K * exp H)
  ring

variable (S : RefreshSchedule M)

/-- G4.18 with a single prefactor for every horizon, leaf family, depth and row.
The same prefactor bounds the additive error in the depth recursion. -/
theorem horizon_source [NeZero m] (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (p : ℕ) (hp : 0 < p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {H : ℝ}, 0 ≤ H →
      (H * (historicalBinMomentBound M H p + 3/sqrt 2) ≤ A * exp (sourceExponent M * H)) ∧
      ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
        (∀ i x, |F i x| ≤ 1) → ∀ k n : ℕ,
          MemLp (S.wordOrbitSource F k n H) p (runLaw M.toSamplerData n) ∧
          lpNorm (S.wordOrbitSource F k n H) p (runLaw M.toSamplerData n) ≤
            A * exp (sourceExponent M * H) * ((k:ℝ)+1)^2 := by
  obtain ⟨R,hR⟩ := sourceRho_bddAbove
  have hR' : 0 ≤ R := (sourceRho_nonneg 0).trans (hR (mem_range_self 0))
  let w := fullWordEntropyConstant M m
  have hw : 1 ≤ w := one_le_fullWordEntropyConstant M m
  let C := 700 * ((p:ℝ)+6) * (1 + 2 * (2:ℝ)^M.T) * exp (2 * (2:ℝ)^M.T)
  let D := (((2+(p:ℝ))/sqrt 2 + 2/exp 1) + 3/sqrt 2) * exp (2 * (2:ℝ)^M.T)
  let A := C * (1+R) * w
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨max A D, hD.trans (le_max_right _ _), ?_⟩
  intro H hH
  refine ⟨(historicalBin_horizon M p hH).trans
    (mul_le_mul_of_nonneg_right (le_max_right A D) (exp_nonneg _)), ?_⟩
  intro F hF hb k n
  let v := w*((k:ℝ)+1)^2
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le hw (one_le_pow₀ (by simp))
  have hv' : 0 ≤ v := zero_le_one.trans hv
  have hsv : sqrt v ≤ v := (sqrt_le_iff).mpr
    ⟨hv', by nlinarith [mul_nonneg hv' (sub_nonneg.mpr hv)]⟩
  have prop := S.wordOrbitTest_properties hF hb (k := k)
  obtain ⟨hm,hh⟩ := S.localized_source_rate hInv
    (S.fullWordSourceBrackets hInv F k hF hb) n p hp hH
    (fun i => (prop i).1) (σ := 1) (fun i =>
      (lpNorm_mono_real (memLp_const (1:ℝ)) (prop i).2).trans_eq (by simp))
    le_rfl hv (fun j => RefreshSchedule.invariantWordTemplate_log_card M m k j (Nat.pos_of_ne_zero (NeZero.ne m)))
    (S.measurable_wordOrbitSource hF hb k n hH)
  refine ⟨hm, hh.trans ?_⟩
  simp only [sourcePsi, log_one, sub_zero, sqrt_one, mul_one]
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    localizedSourceConstant M H p * (sqrt v + v*sourceRho n)
        ≤ (C * exp (sourceExponent M * H)) * (v + v*R) :=
      mul_le_mul (localizedSource_horizon M p hH) (add_le_add hsv
        (mul_le_mul_of_nonneg_left (hR (mem_range_self n)) hv'))
        (by have := sourceRho_nonneg n; positivity) (by positivity)
    _ = A * exp (sourceExponent M * H) * ((k:ℝ)+1)^2 := by unfold A v; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_nonneg _)) (sq_nonneg _)

end ParticleReview.Shrinking
