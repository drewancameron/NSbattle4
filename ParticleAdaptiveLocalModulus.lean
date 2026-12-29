module

public import ParticleAdaptiveLocalRecord
public import ParticleAdaptiveLocalStrip
public import ParticleAdaptiveLocalError
import all WordDifferenceModulus

/-! # G4.28 and G4.32 on adaptive rows

The time strip is integrated separately for every bounded Borel test.
At each step the same strict cut is prepended to both words. Closing the
recursion at a fixed row retains the finite deterministic depth envelope. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)
variable {H : ℝ} (hsel : S.Selects W H)
include hsel

/-- Integrate G4.28 at one test. The next class only has to dominate
the inflow term and have an integrable time envelope. -/
theorem centeredRecord_small_test_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : t ∈ Icc 0 H) {g : Point d → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, |g x| ≤ B) {a : ℝ} (ha : (∫ x, |g x| ∂M.prior) ≤ a)
    {R : ℝ → ℝ} (hR : IntervalIntegrable R volume 0 t)
    (hInfl : ∀ s ∈ Icc 0 t, ∀ p : P, ∀ q ∈ Icc (0:ℝ) 1,
      |S.centeredRecord n ω s (cutTest M q (refreshProduct M (W.schedule p).moves q g))| ≤ R s) :
    |S.centeredRecord n ω t g| ≤
      (|S.interpolatedSource n g ω t| + S.centeredClassError n H a B ω) +
      ∫ s in 0..t, R s := by
  let N := population n
  let Q := S.scaledCurrentCutoffGrid n H ω
  let α := S.historicalAtomMaximum n ⌈N*H⌉₊ ω
  let E := B * (exp (2*H) * Q^2 / (2*sqrt N) + sqrt N * α + 6 / sqrt N)
  let D := fun s => S.recordPredictiveDrift H n ω s g
  let strip := fun s => S.cutoffStripMean n ω g (completed n s)
  have hN : 0 < N := by unfold N population; positivity
  have hQ : 0 ≤ Q := S.scaledCurrentCutoffGrid_nonneg n H ω
  have hα : 0 ≤ α := S.historicalAtomMaximum_nonneg n _ ω
  have hB₀ := (abs_nonneg _).trans (hB 0)
  have hE : 0 ≤ E := by unfold E; positivity
  obtain ⟨hi,hstrip⟩ := S.integrated_cutoffStripMean_le n ω ht hg hB
  have hW : IntervalIntegrable strip volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hi.mono_set Ioc_subset_Icc_self)
  have hw : sqrt N * (∫ s in 0..t, strip s) ≤ 2*exp (2*H)*a*(Q + 1/sqrt N) := by
    rw [intervalIntegral.integral_of_le ht.1, setIntegral_congr_set Ioc_ae_eq_Icc]
    apply hstrip.trans
    rw [mul_right_comm (2 * exp (2*H))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)
  have hD : IntervalIntegrable D volume 0 t := S.intervalIntegrable_recordPredictiveDrift n ω ht hg hB
  have hd : |∫ s in 0..t, D s| ≤ (∫ s in 0..t, R s) + sqrt N * (∫ s in 0..t, strip s) + H*E := by
    have hI := hR.add (hW.const_mul (sqrt N))
    apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    apply (intervalIntegral.integral_mono_on ht.1 hD.abs
      (hI.add (intervalIntegrable_const (c := E))) ?_).trans
    · rw [intervalIntegral.integral_add hI intervalIntegrable_const,
        intervalIntegral.integral_add hR (hW.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right ht.2 hE) _
    · intro s hs
      let k := completed n s
      have hk : k ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left (hs.2.trans ht.2) hN.le)
      obtain ⟨p,hp⟩ := hsel hk (S.live n ω k) (ω.2 k).1
      have hr : (S.select n k (S.live n ω k) (ω.2 k).1).Reversible := hp.symm ▸ W.reversible p
      have hi := hInfl s hs p _ (S.currentMass_bounds n ω k)
      rw [← hp] at hi
      exact (S.abs_recordPredictiveDrift_centered_le n ω ⟨hs.1, hs.2.trans ht.2⟩ hr hg hB).trans
        (add_le_add_left (add_le_add_left hi _) _)
  have hrec : S.centeredRecord n ω t g = S.interpolatedSource n g ω t + ∫ s in 0..t, D s :=
    S.centeredRecord_eq_initial_add_noise_add_drift ht n ω hg hB
  rw [hrec]
  apply (abs_add_le ..).trans
  apply (add_le_add le_rfl (hd.trans (add_le_add_left (add_le_add_right hw _) _))).trans_eq
  change _ = (_ + (2*exp (2*H)*a*(Q+1/sqrt N) +
    B*(H*exp (2*H)*Q^2/(2*sqrt N) + H*(sqrt N*α) + 6*H/sqrt N))) + _
  unfold E
  ring

/-- A chosen letter acts on both words and contracts the prior distance.
The strip estimate has already been integrated at each deterministic test. -/
theorem localRecord_recursion [NeZero m] {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : t ∈ Icc 0 H) :
    S.localRecord W F k ε n ω t ≤
      (S.localSource W F k ε n H ω + S.centeredClassError n H (2*ε^2) 2 ω) +
      ∫ s in 0..t, S.localRecord W F (k+1) ε n ω s := by
  let := W.localIndex_nonempty F k hε
  apply ciSup_le
  intro z
  obtain ⟨hg,hB⟩ := W.localTest_properties hF hb z
  apply (S.centeredRecord_small_test_le W hsel n ω ht hg hB
    (a := 2*ε^2) z.property.le
    (S.intervalIntegrable_localRecord W hF hb hε (k+1) n ω ht.1) ?_).trans
  · exact add_le_add_left (add_le_add_left (S.le_localSource W hF hb ω ht z) _) _
  · intro s hs p q hq
    obtain ⟨y,he⟩ := W.localTest_prepend hF hb z p ⟨q,hq⟩
    exact he ▸ S.le_localRecord W hF hb ω hs.1 y

/-- G4.32 for two words of length at most one with strict prior
L¹ distance below 2ε². Both terminal walks and masses may vary.
The factorial remainder is sent to zero before changing rows. -/
theorem localMaximum_moment [NeZero m] (E : S.Envelope H) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
        MemLp (S.localMaximum W F 0 ε n H) 2 (runLaw M.toSamplerData n) ∧
        lpNorm (S.localMaximum W F 0 ε n H) 2 (runLaw M.toSamplerData n) ≤
          C * (sourcePsi ε + sourceRho n) := by
  obtain ⟨B,hB,hsrc⟩ := S.localSource_moment_order W E (m := m) 2 (by decide) hH
  obtain ⟨C,hC,herr⟩ := S.centeredClassError_moment W E hsel hH
  refine ⟨exp H*(B+C)*(1+2*H+H^2+H), by positivity, ?_⟩
  intro F hf hb n ε hε hu
  let e := S.centeredClassError n H (2*ε^2) 2
  let μ := runLaw M.toSamplerData n
  let A (j : ℕ) := S.localSource W F j ε n H + e
  let R := (B+C)*(sourcePsi ε+sourceRho n)
  have hx := sourcePsi_nonneg hε.le
  have hy := sourceRho_nonneg n
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨he,he'⟩ := herr n ε
  have he'' : lpNorm e 2 μ ≤ C*(sourcePsi ε + sourceRho n) :=
    he'.trans (mul_le_mul_of_nonneg_left
      (add_le_add (sq_le_sourcePsi hε.le hu) (log_cost_le n)) hC)
  have hA (j) : MemLp (A j) 2 μ ∧ lpNorm (A j) 2 μ ≤ R*((j:ℝ)+1)^2 := by
    obtain ⟨hm,hn⟩ := hsrc F hf hb j n ε hε hu
    norm_num only [Nat.cast_ofNat] at hm hn
    refine ⟨hm.add he,(lpNorm_add_le hm (by norm_num)).trans ?_⟩
    have hc := le_mul_of_one_le_right (mul_nonneg hC (add_nonneg hx hy))
      (one_le_pow₀ (show (1:ℝ) ≤ (j:ℝ)+1 by simp) (n := 2))
    exact (add_le_add hn (he''.trans hc)).trans_eq (by unfold R; ring)
  obtain ⟨hm,hn⟩ := centered_depth_limit μ hH
    (show 0 ≤ 2*sqrt (population n)*(1+H)*2 by positivity) hR
    (fun j => S.localRecord W F j ε n) A
    (S.measurable_localMaximum W hf hb hε 0 n hH)
    (fun j ω _ ht => S.localRecord_bounds W hf hb hε j n ω ht)
    (fun j ω _ ht => S.intervalIntegrable_localRecord W hf hb hε j n ω ht.1)
    (fun j ω _ ht => S.localRecord_recursion W hsel hf hb j hε n ω ht) hA
  exact ⟨hm,hn.trans_eq (by unfold R; ring)⟩

end ParticleReview.AdaptiveRule
