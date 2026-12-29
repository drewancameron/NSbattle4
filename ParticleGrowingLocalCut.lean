module

public import ParticleGrowingLocalModulus
public import ParticleGrowingPolygon
import CenteredClassError

/-! # Nearby random cuts for an ordered product on the batch row

G4.33–34 at depth one. The localization complement uses fourth
moments on the same row. A single nonnegative majorant controls every
time in every eligible cell, including both endpoints.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem centeredRecord_sub {n : ℕ} (κ : Width n) (ω : Noise M κ) (j : ℕ) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C) :
    centeredRecord S κ ω j (fun x => f x - g x) =
      centeredRecord S κ ω j f - centeredRecord S κ ω j g := by
  have hsub : center M κ j (fun x => f x - g x) = center M κ j f - center M κ j g := by
    rw [center_eq_integral M κ j (f := fun x => f x - g x) (hf.sub hg) (fun x =>
          (abs_sub ..).trans (add_le_add (bf x) (bg x))),
        center_eq_integral M κ j hf bf,center_eq_integral M κ j hg bg,
        ← integral_sub ((integrable_density M κ j).mul_bdd hf.aestronglyMeasurable (ae_of_all _ bf))
          ((integrable_density M κ j).mul_bdd hg.aestronglyMeasurable (ae_of_all _ bg))]
    simp only [mul_sub]
  simp only [centeredRecord, hsub, recordMean, Finset.sum_sub_distrib]
  ring

namespace Wide

/-- Both sources of displacement are on the root-population scale.
The right endpoint costs D and the random threshold costs R. -/
theorem scaled_cell_gap {n : ℕ} (κ : Width n) (ω : Noise M κ) {j : ℕ} {s R : ℝ}
    (hs : s ∈ Icc (time κ j) (time κ (j+1)))
    {D : ℝ} (hp : sqrt (population n) * fraction κ < D)
    (hq : sqrt (population n) * |threshold S κ ω j - r (time κ (j+1))| ≤ R) :
    |threshold S κ ω j - r s| < (R+D) / sqrt (population n) := by
  have hu : 0 < sqrt (population n) := by unfold population; positivity
  apply (lt_div_iff₀' hu).mpr
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (r (time κ (j+1))) _) hu.le).trans_lt
  rw [mul_add]
  exact add_lt_add_of_le_of_lt hq
    ((mul_le_mul_of_nonneg_left (cell_cut_gap κ j hs) hu.le).trans_lt hp)

/-- Change the actual next threshold to the deterministic time cut
both in the strict indicator and in the entire walk for widths O(√N). -/
theorem inflow_random_cut (K : ∀ n, Width n)
    (hw : RootBound K)
    (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    {g : Point d → ℝ} (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ W : Noise M (K n) → ℝ, 0 ≤ W ∧ MemLp W 2 (runLaw M (K n)) ∧
      lpNorm W 2 (runLaw M (K n)) < ε ∧ ∀ ω j, time (K n) j ≤ H →
        ∀ s ∈ Icc (time (K n) j) (time (K n) (j+1)),
        let X := fun a => centeredRecord S (K n) ω j (cutTest M a (refreshProduct M S.moves a g))
        |X (threshold S (K n) ω j) - X (r s)| ≤ W ω := by
  let F : Fin 2 → Point d → ℝ := ![fun _ => 1, g]
  have hF : ∀ i, Measurable (F i) := by
    intro i; fin_cases i
    · exact measurable_const
    · exact hg
  have bF : ∀ i x, |F i x| ≤ 1 := by
    intro i; fin_cases i
    · simp [F]
    · exact bg
  obtain ⟨B,hB,hX⟩ := wordRecord_bound S (m := 2) hrev 4 (by decide) hH
  obtain ⟨C,hC,hQ⟩ := fluctuations_bound S hrev 4 (by decide) hH
  have ht : Tendsto (fun R : ℝ => (2/R)*(B*4*C)) atTop (𝓝 0) := by
    simpa using (Tendsto.const_div_atTop (𝕜 := ℝ) tendsto_id (2:ℝ)).mul_const (B*4*C)
  obtain ⟨R,hR,hR'⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually_lt_const (half_pos hε))).exists
  obtain ⟨D,hD,hwidth⟩ := hw.scaled_fraction_lt
  let δ (n : ℕ) := (R+D) / sqrt (population n)
  have hd : Tendsto δ atTop (𝓝 0) := (tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop _
  have hδ (n : ℕ) : 0 ≤ δ n := by unfold δ; positivity
  have hhalf := hw.fraction_tendsto.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [hhalf,Wide.halfDifference_modulus S hF bF K hw hrev hH 1 hδ hd (show 0 < ε/4 by positivity),
    hwidth] with n hkn h hp
  obtain ⟨Z,hz,hm,hl,hZ⟩ := h
  obtain ⟨X,hx,mx,lx,hX'⟩ := hX F hF bF 0 rfl 1 (K n) hkn
  obtain ⟨Q,hq,mq,lq,hQ'⟩ := hQ (K n) hkn hg bg
  norm_num at mx lx mq lq
  obtain ⟨hm',hl'⟩ := lpNorm_mul_four_four_le mx mq
  have hc : 0 ≤ 2/R := by positivity
  refine ⟨(2:ℝ) • Z + (2/R) • (X*Q), fun ω =>
    add_nonneg (mul_nonneg zero_le_two (hz ω)) (mul_nonneg hc (mul_nonneg (hx ω) (hq ω))),
    (hm.const_smul _).add (hm'.const_smul _), ?_, ?_⟩
  · apply lt_of_le_of_lt (lpNorm_add_le (hm.const_smul _) (by norm_num))
    rw [lpNorm_const_smul,lpNorm_const_smul, nnnorm_of_nonneg zero_le_two, nnnorm_of_nonneg hc]
    have hprod := (mul_le_mul_of_nonneg_left (hl'.trans
      (mul_le_mul lx lq lpNorm_nonneg (by positivity))) hc).trans_lt hR'
    change 2 * lpNorm Z 2 (runLaw M (K n)) + (2/R) * lpNorm (X*Q) 2 (runLaw M (K n)) < ε
    linarith only [hl,hprod]
  intro ω j hj s hs Y
  let a : Icc (0:ℝ) 1 := ⟨_,threshold_mem S (K n) ω j⟩
  let b : Icc (0:ℝ) 1 := ⟨r s,(exp_pos _).le,exp_le_one_iff.mpr
    (neg_nonpos.mpr ((time_nonneg (K n) j).trans hs.1))⟩
  let z (u : Icc (0:ℝ) 1) : WordOrbitIndex 2 1 := ⟨1,[.inflow u],by simp⟩
  change |Y a - Y b| ≤ 2*Z ω + (2/R)*(X ω*Q ω)
  by_cases h : Q ω ≤ R
  · apply le_add_of_le_of_nonneg _ (mul_nonneg hc (mul_nonneg (hx ω) (hq ω)))
    have hd' : |a.val - b.val| < δ n :=
      scaled_cell_gap S (K n) ω hs hp ((hQ' ω j hj).2.1.trans h)
    let w : WordDifferenceIndex 2 1 0 (δ n) :=
      ⟨1,[],[(true,a,b)],by simp,by simp,by simpa using hd'⟩
    have he : (fun x => S.wordOrbitTest F (z a) x - S.wordOrbitTest F (z b) x) =
        fun x => 2 * halfDifference S F w x := by
      funext x
      change _ = 2 * ((S.wordOrbitTest F (z a) x - S.wordOrbitTest F (z b) x)/2)
      ring
    obtain ⟨ma,ba⟩ := S.wordOrbitTest_properties hF bF (z a)
    obtain ⟨mb,bb⟩ := S.wordOrbitTest_properties hF bF (z b)
    change |centeredRecord S (K n) ω j (S.wordOrbitTest F (z a)) -
      centeredRecord S (K n) ω j (S.wordOrbitTest F (z b))| ≤ _
    rw [← centeredRecord_sub S (K n) ω j ma mb ba bb, he, centeredRecord_const_mul, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hZ ω j hj w) zero_le_two
  · apply le_add_of_nonneg_of_le (mul_nonneg zero_le_two (hz ω))
    refine (abs_sub ..).trans ((add_le_add (hX' ω j hj (z a)) (hX' ω j hj (z b))).trans ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) (hx ω)]

end Wide

theorem scaled_cell_gap {n : ℕ} (κ : Width n) (ω : Noise M κ) {j : ℕ} {s R : ℝ}
    (hs : s ∈ Icc (time κ j) (time κ (j+1)))
    (hp : sqrt (population n) * fraction κ < 1)
    (hq : sqrt (population n) * |threshold S κ ω j - r (time κ (j+1))| ≤ R) :
    |threshold S κ ω j - r s| < (R+1) / sqrt (population n) :=
  Wide.scaled_cell_gap S κ ω hs hp hq

/-- Change the actual next threshold to the deterministic time cut
both in the strict indicator and in the entire walk for widths o(√N). -/
theorem inflow_random_cut (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / sqrt (population n)) atTop (𝓝 0))
    (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    {g : Point d → ℝ} (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ W : Noise M (K n) → ℝ, 0 ≤ W ∧ MemLp W 2 (runLaw M (K n)) ∧
      lpNorm W 2 (runLaw M (K n)) < ε ∧ ∀ ω j, time (K n) j ≤ H →
        ∀ s ∈ Icc (time (K n) j) (time (K n) (j+1)),
        let X := fun a => centeredRecord S (K n) ω j (cutTest M a (refreshProduct M S.moves a g))
        |X (threshold S (K n) ω j) - X (r s)| ≤ W ω :=
  Wide.inflow_random_cut S K (Wide.RootBound.of_tendsto hw) hrev hH hg bg hε

end ParticleReview.Growing
