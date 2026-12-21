module

public import RefreshDifferenceRecord
public import RefreshCenteredDrift
public import RefreshCenteredError
import all WordDifferenceModulus

/-! # G4.28 and G4.32 on scheduled rows

The time strip is integrated separately for every bounded Borel test.
At each step the same strict cut is prepended to both words. Closing the
recursion at a fixed row retains the finite deterministic depth envelope. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling.RefreshSchedule
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)
variable (hrev : S.Reversible)
include hrev

/-- Integrate G4.28 at one test. The next class only has to dominate
the inflow term and have an integrable time envelope. -/
theorem centeredRecord_small_test_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {g : Point d → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, |g x| ≤ B) {a : ℝ} (ha : (∫ x, |g x| ∂M.prior) ≤ a)
    {R : ℝ → ℝ} (hR : IntervalIntegrable R volume 0 t)
    (hInfl : ∀ s ∈ Icc 0 t, ∀ q ∈ Icc (0:ℝ) 1,
      |S.centeredRecord n ω s (cutTest M q (refreshProduct M S.moves q g))| ≤ R s) :
    |S.centeredRecord n ω t g| ≤
      (|S.interpolatedSource n g ω t| + S.centeredClassError n H a B ω) +
      ∫ s in 0..t, R s := by
  let N := population n
  let Q := S.scaledCurrentCutoffGrid n H ω
  let α := S.historicalAtomMaximum n ⌈N*H⌉₊ ω
  let E := B * (exp (2*H) * Q^2 / (2*sqrt N) + sqrt N * α + 6 / sqrt N)
  let D := fun s => S.recordPredictiveDrift H n ω s g
  let W := fun s => S.cutoffStripMean n ω g (completed n s)
  have hN : 0 < N := by unfold N population; positivity
  have hQ : 0 ≤ Q := S.scaledCurrentCutoffGrid_nonneg n H ω
  have hα : 0 ≤ α := S.historicalAtomMaximum_nonneg n _ ω
  have hB₀ := (abs_nonneg _).trans (hB 0)
  have hE : 0 ≤ E := by unfold E; positivity
  obtain ⟨hi,hstrip⟩ := S.integrated_cutoffStripMean_le n ω ht hg hB
  have hW : IntervalIntegrable W volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hi.mono_set Ioc_subset_Icc_self)
  have hw : sqrt N * (∫ s in 0..t, W s) ≤ 2*exp (2*H)*a*(Q + 1/sqrt N) := by
    rw [intervalIntegral.integral_of_le ht.1, setIntegral_congr_set Ioc_ae_eq_Icc]
    apply hstrip.trans
    rw [mul_right_comm (2 * exp (2*H))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)
  have hD : IntervalIntegrable D volume 0 t := S.intervalIntegrable_recordPredictiveDrift n ω ht hg hB
  have hd : |∫ s in 0..t, D s| ≤ (∫ s in 0..t, R s) + sqrt N * (∫ s in 0..t, W s) + H*E := by
    have hI := hR.add (hW.const_mul (sqrt N))
    apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    apply (intervalIntegral.integral_mono_on ht.1 hD.abs
      (hI.add (intervalIntegrable_const (c := E))) ?_).trans
    · rw [intervalIntegral.integral_add hI intervalIntegrable_const,
        intervalIntegral.integral_add hR (hW.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right ht.2 hE) _
    · intro s hs
      exact (S.abs_recordPredictiveDrift_centered_le hrev n ω ⟨hs.1, hs.2.trans ht.2⟩ hg hB).trans
        (add_le_add_left (add_le_add_left (hInfl s hs _ (S.currentMass_bounds n ω _)) _) _)
  have hrec : S.centeredRecord n ω t g = S.interpolatedSource n g ω t + ∫ s in 0..t, D s :=
    S.centeredRecord_eq_initial_add_noise_add_drift ht n ω hg hB
  rw [hrec]
  apply (abs_add_le ..).trans
  apply (add_le_add le_rfl (hd.trans (add_le_add_left (add_le_add_right hw _) _))).trans_eq
  change _ = (_ + (2*exp (2*H)*a*(Q+1/sqrt N) +
    B*(H*exp (2*H)*Q^2/(2*sqrt N) + H*(sqrt N*α) + 6*H/sqrt N))) + _
  unfold E
  ring

/-- G4.28 on the mixed-word difference family. Every adaptive inflow is
prepended with the same mass parameter on the two words. -/
theorem wordDifferenceRecord_drift_recursion [NeZero m] {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k j : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) :
    S.wordDifferenceRecord F k j δ n ω t ≤
      (S.wordDifferenceSource F k j δ n H ω + S.centeredClassError n H (2*(wordDifferenceRadius M k δ)^2) 2 ω) +
      ∫ s in 0..t, S.wordDifferenceRecord F k (j+1) δ n ω s := by
  apply ciSup_le
  intro z
  obtain ⟨hg,hB⟩ := S.wordDifferenceTest_properties hF hb z
  apply (S.centeredRecord_small_test_le hrev n ω ht hg hB
    (S.integral_abs_wordDifferenceTest_le hrev hF hb hδ z)
    (S.intervalIntegrable_wordDifferenceRecord hF hb k (j+1) δ n ω ht.1) ?_).trans
  · exact add_le_add_left (add_le_add_left (S.le_wordDifferenceSource hF hb ω ht z) _) _
  · intro s hs q hq
    have h := S.le_wordDifferenceRecord hF hb ω hs.1 (z.prepend ⟨q,hq⟩)
    rw [S.wordDifferenceTest_prepend hF hb] at h
    exact h

/-- G4.32 on the scheduled row, uniformly over the depth, radius, row and
nonempty family of Borel leaves in the unit envelope. -/
theorem wordDifferenceRecord_modulus [NeZero m] {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (k n : ℕ) (δ : ℝ), 0 ≤ δ →
        let X := fun ω => ⨆ t : ClockInterval H, S.wordDifferenceRecord F k 0 δ n ω t
        MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤
          C*((k:ℝ)+1)^2*(sourcePsi (wordDifferenceRadius M k δ)+sourceRho n) := by
  obtain ⟨B,hB,hsrc⟩ := S.wordDifferenceSource_moment (m := m) hrev hH
  obtain ⟨C,hC,herr⟩ := S.centeredClassError_moment hrev hH
  refine ⟨exp H*(B+C)*(1+2*H+H^2+H), by positivity, ?_⟩
  intro F hf hb k n δ hδ X
  let ε := wordDifferenceRadius M k δ
  let e := S.centeredClassError n H (2*ε^2) 2
  let μ := runLaw M.toSamplerData n
  let A (j : ℕ) := S.wordDifferenceSource F k j δ n H + e
  let R := (B+C)*((k:ℝ)+1)^2*(sourcePsi ε+sourceRho n)
  have hε : 0 ≤ ε := wordDifferenceRadius_nonneg M k δ
  have hx := sourcePsi_nonneg hε
  have hy := sourceRho_nonneg n
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨he,he'⟩ := herr n ε
  have he'' : lpNorm e 2 μ ≤ C*(sourcePsi ε + sourceRho n) :=
    he'.trans (mul_le_mul_of_nonneg_left
      (add_le_add (sq_le_sourcePsi hε (min_le_left ..)) (log_cost_le n)) hC)
  have hA (j) : MemLp (A j) 2 μ ∧ lpNorm (A j) 2 μ ≤ R*((j:ℝ)+1)^2 := by
    obtain ⟨hm,hn⟩ := hsrc F hf hb k j n δ hδ
    exact ⟨hm.add he, (lpNorm_add_le hm (by norm_num)).trans
      ((add_le_add hn he'').trans (prefix_cost k j hx hy hB hC))⟩
  obtain ⟨hm,hn⟩ := centered_depth_limit μ hH
    (show 0 ≤ 2*sqrt (population n)*(1+H)*2 by positivity) hR
    (fun j => S.wordDifferenceRecord F k j δ n) A
    (S.measurable_wordDifferenceRecord_time_sup hf hb k 0 δ n hH)
    (fun j ω _ ht => S.wordDifferenceRecord_bounds hf hb k j δ n ω ht)
    (fun j ω _ ht => S.intervalIntegrable_wordDifferenceRecord hf hb k j δ n ω ht.1)
    (fun j ω _ ht => S.wordDifferenceRecord_drift_recursion hrev hf hb k j hδ n ω ht) hA
  refine ⟨hm, hn.trans_eq ?_⟩
  unfold R ε
  ring

end NestedSampling.RefreshSchedule
