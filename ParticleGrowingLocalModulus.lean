module

public import ParticleWideBase
public import ParticleGrowingLocalSource
public import ParticleGrowingLocalStrip
import all ParticleGrowingDriftBound

/-! # Localized differences on the growing-batch record (G4.28–32)

A common random inflow is prepended at every earlier batch. Induction
on the number of completed batches closes the recursion at fixed row.
The common prefix costs a quadratic factor in the source bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview.Growing
open Batch (majorant majorant_eq_sum majorant_lpNorm majorant_nonneg majorant_mono)
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)
variable {F : Fin m → Point d → ℝ} (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)

namespace Wide

/-- Enlarge the eventual bound slightly to allow strict localization of both endpoints. -/
theorem RootBound.scaled_fraction_lt {K : ∀ n, Width n} (hw : RootBound K) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, sqrt (population n) * fraction (K n) < D := by
  obtain ⟨C,hC⟩ := hw
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [hC] with n hn
  rw [scaled_fraction_eq]
  exact (hn.trans (le_abs_self C)).trans_lt (lt_add_one _)

private theorem drift_bound {p D X L W U : ℝ} (hp : 1 ≤ 3*(1-p))
    (h : |(1-p)*D - (X+L)| ≤ W) (hx : |X| ≤ U) : |D| ≤ 3*U + 3*|L| + 3*W := by
  have h' := abs_sub_le ((1-p)*D) (X+L) 0
  rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-p)] at h'
  linarith only [h',h,hx,abs_add_le X L,mul_le_mul_of_nonneg_right hp (abs_nonneg D)]

include hf hb

private theorem recursion (hrev : S.Reversible) (k : ℕ) {n : ℕ} (κ : Width n) (hκ : fraction κ ≤ 1/2) (ω : Noise M κ)
    {H δ Q : ℝ} (hδ : 0 ≤ δ) (hQ : 0 ≤ Q)
    (hq : ∀ i, time κ i ≤ H →
      sqrt (population n) * |threshold S κ ω i - r (time κ (i+1))| ≤ Q)
    {D : ℝ} (hD₀ : 0 ≤ D) (hp : sqrt (population n) * fraction κ ≤ D)
    {W : ℝ} (hw : 0 ≤ W)
    (herr : ∀ i, time κ i ≤ H → ∀ f : Point d → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      let q := threshold S κ ω i
      let P := refreshProduct M S.moves q f
      |(1 - fraction κ) * predictiveDrift S κ ω i f -
        (centeredRecord S κ ω i (cutTest M q P) +
          sqrt (population n) * priorShift M κ i q f)| ≤ W)
    (Y : ℕ → Noise M κ → ℝ)
    (hY : ∀ l j, time κ j ≤ H → ∀ z : WordDifferenceIndex m k l δ,
        |sourceNumerator S κ (halfDifference S F z) j ω| / sqrt (population n) ≤ Y l ω)
    (U : ℕ → Noise M κ → ℝ)
    (hU : ∀ l, Y l ω + 3*H*W + 6*exp (2*H)*(Q+D)*(wordDifferenceRadius M k δ)^2 ≤ U l ω)
    (j : ℕ) (hj : time κ j ≤ H) (l : ℕ) (z : WordDifferenceIndex m k l δ) :
    |centeredRecord S κ ω j (halfDifference S F z)| ≤ majorant (3*fraction κ) U l j ω := by
  induction j using Nat.strong_induction_on generalizing l with
  | h j ih =>
    let g := halfDifference S F z
    let A (i : ℕ) := majorant (3*fraction κ) U (l+1) i ω
    let L (i : ℕ) := priorShift M κ i (threshold S κ ω i) g
    let u := sqrt (population n)
    obtain ⟨hg,bg,hl⟩ := halfDifference_properties S hf hb hrev hδ z
    have hD (i : ℕ) (hi : i ∈ Finset.range j) :
        |predictiveDrift S κ ω i g| ≤ 3*A i + 3*(u*|L i|) + 3*W := by
      have hij := Finset.mem_range.mp hi
      have ht := (time_mono κ hij.le).trans hj
      let a : Icc (0:ℝ) 1 := ⟨_,threshold_mem S κ ω i⟩
      have hX := ih i hij ht (l+1) (z.prepend a)
      rw [halfDifference_prepend S hf hb] at hX
      simpa only [abs_mul, abs_of_nonneg (sqrt_nonneg _)] using
        drift_bound (triple_survivor κ hκ) (herr i ht g hg bg) hX
    have hsum := (Wide.priorShift_sum_le S κ ω hj hQ hq hp hg bg).trans
      (mul_le_mul_of_nonneg_left hl (by positivity))
    have hW := mul_le_mul_of_nonneg_right ((sequential_le_time κ j).trans hj) hw
    rw [centeredRecord_eq_source_add_drift, majorant_eq_sum]
    refine (abs_add_le ..).trans ?_
    rw [abs_div, abs_of_nonneg (sqrt_nonneg _), abs_mul, abs_of_pos (fraction_pos κ)]
    refine (add_le_add (hY l j hj z) (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hD)) (fraction_pos κ).le)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    change fraction κ * (∑ i ∈ Finset.range j, u * |L i|) ≤ _ at hsum
    change _ ≤ U l ω + 3*fraction κ * ∑ i ∈ Finset.range j, A i
    linarith only [hU l, hsum, hW]

private theorem modulus_aux [NeZero m] (hrev : S.Reversible) (k : ℕ) {n : ℕ} (κ : Width n) (hκ : fraction κ ≤ 1/2)
    {H K δ ε : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {D : ℝ} (hD₀ : 0 ≤ D) (hp : sqrt (population n) * fraction κ ≤ D)
    {Q W : Noise M κ → ℝ} (hQ : 0 ≤ Q) (hm : MemLp Q 2 (runLaw M κ))
    (hl : lpNorm Q 2 (runLaw M κ) ≤ K)
    (hq : ∀ ω i, time κ i ≤ H →
      sqrt (population n) * |threshold S κ ω i - r (time κ (i+1))| ≤ Q ω)
    (hW : 0 ≤ W) (hm' : MemLp W 2 (runLaw M κ)) (hl' : lpNorm W 2 (runLaw M κ) ≤ ε)
    (herr : ∀ ω i, time κ i ≤ H → ∀ f : Point d → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      let q := threshold S κ ω i
      let P := refreshProduct M S.moves q f
      |(1 - fraction κ) * predictiveDrift S κ ω i f -
        (centeredRecord S κ ω i (cutTest M q P) +
          sqrt (population n) * priorShift M κ i q f)| ≤ W ω) :
    let σ := wordDifferenceRadius M k δ
    let B := chainConstant M H 2 * (2*fullWordEntropyConstant M m*((k:ℝ)+1)^2)
    ∃ Z : Noise M κ → ℝ, 0 ≤ Z ∧ MemLp Z 2 (runLaw M κ) ∧
      lpNorm Z 2 (runLaw M κ) ≤ (B * (sourcePsi σ + sourceRho n) +
        3*H*ε + 6*exp (2*H)*σ^2*(K+D)) * exp (12*H) ∧
      ∀ (ω : Noise M κ) (j : ℕ), time κ j ≤ H → ∀ z : WordDifferenceIndex m k 0 δ,
        |centeredRecord S κ ω j (halfDifference S F z)| ≤ Z ω := by
  intro σ B
  choose Y hn hy hb' hY using fun l => halfDifference_source S hf hb hrev hH hδ k l κ hκ
  let a := 6*exp (2*H)*σ^2
  let U (l : ℕ) := Y l + (3*H) • W + a • (Q + (fun _ => D))
  have ha : 0 ≤ a := by unfold a; positivity
  have hc := chainConstant_nonneg M hH 2
  have hw := one_le_fullWordEntropyConstant M m
  have hB : 0 ≤ B := by unfold B; positivity
  have hs : 0 ≤ sourcePsi σ := sourcePsi_nonneg (wordDifferenceRadius_nonneg M k δ)
  have hr := sourceRho_nonneg n
  have hU (l : ℕ) : MemLp (U l) 2 (runLaw M κ) ∧
      lpNorm (U l) 2 (runLaw M κ) ≤ (B * (sourcePsi σ + sourceRho n) +
        3*H*ε + a*(K+D)) * ((l:ℝ)+1)^2 := by
    have hU₁ := (hy l).add (hm'.const_smul (3*H))
    refine ⟨hU₁.add ((hm.add (memLp_const D)).const_smul a),?_⟩
    have hA := lpNorm_add_le (g := (fun _ => D)) hm (by norm_num)
    simp [abs_of_nonneg hD₀] at hA
    have hh : 1 ≤ ((l:ℝ)+1)^2 := one_le_pow₀ (by simp)
    unfold U
    apply (lpNorm_add_le hU₁ (by norm_num)).trans
    rw [lpNorm_const_smul, nnnorm_of_nonneg ha, add_mul (_+_) _ (_^2),add_mul _ (3*H*ε)]
    refine add_le_add ((lpNorm_add_le (hy l) (by norm_num)).trans ?_) ?_
    · rw [lpNorm_const_smul, nnnorm_of_nonneg (by positivity : 0 ≤ 3*H)]
      exact add_le_add (hb' l) ((mul_le_mul_of_nonneg_left hl' (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hh))
    · exact (mul_le_mul_of_nonneg_left (hA.trans (add_le_add_left hl D)) ha).trans
        (le_mul_of_one_le_right (by positivity) hh)
  have h₀ (l : ℕ) (ω) : 0 ≤ U l ω :=
    add_nonneg (add_nonneg (hn l ω) (mul_nonneg (by positivity) (hW ω)))
      (mul_nonneg ha (add_nonneg (hQ ω) hD₀))
  have hp' : 0 ≤ 3*fraction κ := mul_nonneg (by norm_num) (fraction_pos κ).le
  obtain ⟨hz,hZ⟩ := majorant_lpNorm hp' (by norm_num) (by positivity) hU 0 (completed κ H)
  refine ⟨_, majorant_nonneg hp' h₀ 0 (completed κ H), hz, hZ.trans ?_, ?_⟩
  · rw [Nat.cast_zero, zero_add, one_pow, mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (by
      linarith only [(sequential_le_time κ (completed κ H)).trans (time_completed_le κ hH)])
  intro ω j hj z
  have he : j ≤ completed κ H := (completed_time κ j).symm.trans_le (completed_mono κ hj)
  refine (recursion S hf hb hrev k κ hκ ω hδ (hQ ω) (hq ω) hD₀ hp (hW ω) (herr ω) Y
    (fun l => hY l ω) U ?_ j hj 0 z).trans (majorant_mono hp' h₀ 0 ω he)
  intro l
  simp only [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul,a,σ]
  exact le_of_eq (by ring)

/-- For any deterministic shrinking radius, a vanishing row L²
majorant works for all grid points through H and all pairs at that
radius, provided the width is O(√N). The family, horizon and body depth are fixed. -/
theorem halfDifference_modulus [NeZero m] (K : ∀ n, Width n)
    (hw : RootBound K)
    (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    (k : ℕ) {δ : ℕ → ℝ} (hδ : ∀ n, 0 ≤ δ n) (hd : Tendsto δ atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ Z : Noise M (K n) → ℝ, 0 ≤ Z ∧ MemLp Z 2 (runLaw M (K n)) ∧
      lpNorm Z 2 (runLaw M (K n)) < ε ∧
      ∀ (ω : Noise M (K n)) (j : ℕ), time (K n) j ≤ H → ∀ z : WordDifferenceIndex m k 0 (δ n),
        |centeredRecord S (K n) ω j (halfDifference S F z)| ≤ Z ω := by
  obtain ⟨D,hD,hwidth⟩ := hw.scaled_fraction_lt
  let B := chainConstant M H 2 * (2*fullWordEntropyConstant M m*((k:ℝ)+1)^2)
  let σ := fun n => wordDifferenceRadius M k (δ n)
  have hs : Tendsto σ atTop (𝓝 0) := by
    simpa [σ,wordDifferenceRadius] using (tendsto_const_nhds (x := (1:ℝ))).min
      ((hd.const_mul ((2^(M.T+1)-1)*(k:ℝ))).sqrt)
  have hψ : Tendsto (fun n => sourcePsi (σ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sourcePsi,zero_mul] using continuousAt_sourcePsi_zero.tendsto.comp hs
  have hρ := tendsto_sourceRho
  obtain ⟨C,hC,hq⟩ := fluctuations_bound S hrev 2 (by decide) hH
  let e := ε / (3*H*exp (12*H)+1)
  have he : 0 < e := by unfold e; positivity
  have he' : 3*H*e * exp (12*H) < ε := by
    have h : e * (3*H*exp (12*H)+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [h,he]
  have hlim := ((((hψ.add hρ).const_mul B).add_const (3*H*e)).add
    (((hs.pow 2).const_mul (6*exp (2*H))).mul_const (C+D))).mul_const (exp (12*H))
  simp only [zero_add, add_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_mul] at hlim
  have hhalf := hw.fraction_tendsto.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [hhalf,drift_approximation S hrev K hhalf hH he,
    hwidth, hlim.eventually_lt_const he']
    with n hkn herr' hp hn
  obtain ⟨W,hW,hm',hl',herr⟩ := herr'
  obtain ⟨Q,hQ,hm,hl,hq'⟩ := hq (K n) hkn (f := fun _ => 1) measurable_const (fun _ => by simp)
  norm_num only [Nat.cast_ofNat] at hm hl
  obtain ⟨Z,hz,hmz,hlz,hZ⟩ := modulus_aux S hf hb hrev k (K n) hkn hH hC (hδ n) he.le hD.le hp.le
    hQ hm hl (fun ω i hi => (hq' ω i hi).2.1) hW hm' hl'.le herr
  exact ⟨Z,hz,hmz,hlz.trans_lt hn,hZ⟩

end Wide

include hf hb in
/-- For any deterministic shrinking radius, a vanishing row L²
majorant works for all grid points through H and all pairs at that
radius, provided the width is o(√N). The family, horizon and body depth are fixed. -/
theorem halfDifference_modulus [NeZero m] (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / sqrt (population n)) atTop (𝓝 0))
    (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    (k : ℕ) {δ : ℕ → ℝ} (hδ : ∀ n, 0 ≤ δ n) (hd : Tendsto δ atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ Z : Noise M (K n) → ℝ, 0 ≤ Z ∧ MemLp Z 2 (runLaw M (K n)) ∧
      lpNorm Z 2 (runLaw M (K n)) < ε ∧
      ∀ (ω : Noise M (K n)) (j : ℕ), time (K n) j ≤ H → ∀ z : WordDifferenceIndex m k 0 (δ n),
        |centeredRecord S (K n) ω j (halfDifference S F z)| ≤ Z ω :=
  Wide.halfDifference_modulus S hf hb K (Wide.RootBound.of_tendsto hw) hrev hH k hδ hd hε

end ParticleReview.Growing
