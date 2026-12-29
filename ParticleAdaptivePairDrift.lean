module

public import ParticleAdaptivePairRecord
public import ParticleAdaptivePairError

/-! # Propagating a small change of walk through the adaptive drift

In G3.34 the unit-cut error is multiplied by the envelope of the
difference. An arbitrary common prefix preserves this envelope. Only
the inflow word has to be iterated, with coefficient one. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)
variable {H ε : ℝ} (hsel : S.Selects W H) {F : Fin m → Point d → ℝ}
  (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
  (hε : 0 < ε) (hu : ε ≤ 1)
include hsel hf hb hε hu

theorem pairDrift_le {k n : ℕ} (z : W.PairIndex m k ε)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : t ∈ Icc 0 H) :
    |S.recordPredictiveDrift H n ω t (W.pairTest F z)| ≤
      S.pairRecord W F (k+1) ε n ω t + ε * S.pairError W n H ω := by
  let j := completed n t
  let N := population n
  let q := S.currentMass n ω j
  have hN : 0 < N := by unfold N population; positivity
  have hj : j ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 hN.le)
  obtain ⟨p,hp⟩ := hsel hj (S.live n ω j) (ω.2 j).1
  have hrev : (S.select n j (S.live n ω j) (ω.2 j).1).Reversible := hp.symm ▸ W.reversible p
  have hq := S.currentMass_bounds n ω j
  have hi := S.le_pairRecord W hf hb hu ω ht.1 (z.prepend p ⟨q,hq⟩)
  rw [W.pairTest_prepend hf hb,← hp] at hi
  obtain ⟨hm,hb'⟩ := W.pairTest_properties hf hb z
  have ha := S.recordMean_le_historicalAtomMaximum n _ ω
    (hj.trans (Nat.floor_le_ceil (N*H))) q
  have hcut : 0 ≤ S.strictCutError n ω t := Real.iSup_nonneg fun _ => abs_nonneg _
  have hfrac : 2 + (N*t-j) ≤ 3 := by linarith [show N*t-j < 1 from Nat.self_sub_floor_lt_one _]
  have hc := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) hcut
  have hm' := mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg N)
  have hs := div_le_div_of_nonneg_right hfrac (Real.sqrt_nonneg N)
  apply (S.abs_recordPredictiveDrift_le n ω ht hrev hm hb').trans
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left (S.le_pairError W n ω ht) hε.le) _)
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) hm') hs) hε.le
  dsimp only [q,j,N] at hi hsum
  simp only [div_eq_mul_inv] at hsum ⊢
  linarith only [hi,hsum]

theorem pairRecord_recursion [NeZero m] (k n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    S.pairRecord W F k ε n ω t ≤
      (S.pairSource W F k ε n H ω + H * ε * S.pairError W n H ω) +
      1 * ∫ s in 0..t, S.pairRecord W F (k+1) ε n ω s := by
  let R := S.pairRecord W F (k+1) ε n ω
  let e := ε * S.pairError W n H ω
  have he : 0 ≤ e := mul_nonneg hε.le (S.pairError_nonneg W n H ω)
  have hI := S.intervalIntegrable_pairRecord W hf hb hε hu (k+1) n ω ht.1
  let := W.pairIndex_nonempty (m := m) k hε
  apply ciSup_le
  intro z
  have hsrc := S.le_pairSource W hf hb hu ω ht z
  obtain ⟨hm,hb'⟩ := W.pairTest_properties hf hb z
  let D s := S.recordPredictiveDrift H n ω s (W.pairTest F z)
  have hD := S.intervalIntegrable_recordPredictiveDrift n ω ht hm hb'
  have hd : |∫ s in 0..t, D s| ≤ (∫ s in 0..t, R s) + H*e := by
    apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    apply (intervalIntegral.integral_mono_on ht.1 hD.abs (hI.add intervalIntegrable_const)
      (fun s hs => S.pairDrift_le W hsel hf hb hε hu z ω ⟨hs.1,hs.2.trans ht.2⟩)).trans
    rw [intervalIntegral.integral_add hI intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right ht.2 he) _
  rw [S.centeredRecord_eq_initial_add_noise_add_drift ht n ω hm hb']
  apply (abs_add_le ..).trans
  exact (add_le_add hsrc hd).trans_eq (by dsimp only [e,R]; ring)

end ParticleReview.AdaptiveRule
