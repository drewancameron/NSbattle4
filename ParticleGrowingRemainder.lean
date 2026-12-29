module

public import ParticleGrowingBinBound
public import ParticleGrowingSource

/-! # G4.17 for the source of an ordered refreshment schedule

The whole final bracket is controlled pathwise using the ceiling event,
the survivor denominator and the positive product of the uncensored factors.
Prior invariance is used only for the moments of the finite maximum. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling EvidenceBounds
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The source of all completed batches is linear on bounded Borel representatives. -/
theorem sourceNumerator_sub (k : Width n) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C) (j : ℕ) (ω : Noise M k) :
    sourceNumerator S k (f-g) j ω = sourceNumerator S k f j ω - sourceNumerator S k g j ω := by
  have bi {μ : Measure (Point d)} [IsFiniteMeasure μ] :
      Integrable f μ ∧ Integrable g μ :=
    ⟨.of_bound hf.aestronglyMeasurable _ (ae_of_all _ bf),.of_bound hg.aestronglyMeasurable _ (ae_of_all _ bg)⟩
  have hsub (l : ℕ) (i : Slot k) : innovation S k l i (f-g) ω =
      innovation S k l i f ω - innovation S k l i g ω := by
    unfold innovation prediction
    simp only [Pi.sub_apply, integral_sub (bi (μ := childLaw S k (live S k ω l) (ω.2 l).1)).1 bi.2]
    ring
  simp only [sourceNumerator, hsub, integral_sub (bi (μ := M.prior)).1 bi.2,
    Pi.sub_apply,Finset.sum_sub_distrib]
  ring

/-- The deterministic test (I + D R)w used in the ceiling-event historical record. -/
def sourceRemainderWeight (H : ℝ) (w : Point d → ℝ) (x : Point d) : ℝ :=
  w x + (2*H+1)*(refreshEnvelope S.moves w) x

private theorem mean_remainder_weight (k : Width n) (ω : Noise M k)
    (l : ℕ) (w : Point d → ℝ) (H : ℝ) :
    recordMean S k ω l (sourceRemainderWeight S H w) =
      recordMean S k ω l w + (2*H+1)*recordMean S k ω l (refreshEnvelope S.moves w) := by
  simp only [recordMean,sourceRemainderWeight,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

/-- Exact expression using completed births and their own survivor predictions. -/
theorem sourceNumerator_eq_recordMean (k : Width n) (j : ℕ) (g : Point d → ℝ)
    (ω : Noise M k) :
    sourceNumerator S k g j ω =
      population n * (recordMean S k ω j g - ∫ x, g x ∂M.prior) -
        ∑ l ∈ Finset.range j, width k * prediction S k (live S k ω l) (ω.2 l).1 g := by
  have hN : 0 < population n := by unfold population; positivity
  simp only [sourceNumerator, innovation, recordMean, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Label, Slot, width, Fintype.card_fin, nsmul_eq_mul]
  rw [show (↑(n+2 : ℕ) : ℝ) = population n by simp [population]]
  field_simp
  ring

/-- A positive final width dominates every smaller nonnegative payoff at
every batch through the ceiling of H/p. -/
theorem source_positive_remainder_le (k : Width n) (hk : fraction k ≤ 1/2) {H : ℝ} (hH : 0 ≤ H)
    {g w : Point d → ℝ} (hg : Measurable g) (hw : Measurable w) (hn : 0 ≤ g) (hgw : g ≤ w)
    {B : ℝ} (hb : ∀ x, w x ≤ B) (ω : Noise M k)
    (j : ℕ) (hj : j ≤ ⌈H / fraction k⌉₊) :
    |sourceNumerator S k g j ω| / sqrt (population n) ≤
      sqrt (population n)*(recordMean S k ω ⌈H / fraction k⌉₊ (sourceRemainderWeight S H w) +
        ∫ x, w x ∂M.prior) := by
  let N := population n
  let J := ⌈H / fraction k⌉₊
  let R := refreshEnvelope S.moves w
  let P (l : ℕ) (f : Point d → ℝ) := prediction S k (live S k ω l) (ω.2 l).1 f
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hw0 : 0 ≤ w := hn.trans hgw
  have bg (x) := (abs_of_nonneg (hn x)).trans_le ((hgw x).trans (hb x))
  have bw (x) := (abs_of_nonneg (hw0 x)).trans_le (hb x)
  have hR := (refreshEnvelope_properties S.moves S.markov_moves hw hw0 bw).2.1
  have hi : (∫ x, g x ∂M.prior) ≤ ∫ x, w x ∂M.prior := integral_mono
    (.of_bound hg.aestronglyMeasurable B (ae_of_all _ bg))
    (.of_bound hw.aestronglyMeasurable B (ae_of_all _ bw)) hgw
  have hπ := integral_nonneg (μ := M.prior) hw0
  have hp (l : ℕ) : 0 ≤ P l g ∧ P l g ≤ P l w := by
    let μ := childLaw S k (live S k ω l) (ω.2 l).1
    exact ⟨integral_nonneg hn,integral_mono_of_nonneg (ae_of_all μ hn)
      (.of_bound hw.aestronglyMeasurable B (ae_of_all μ bw)) (ae_of_all μ hgw)⟩
  have hrec := (recordMean_mono S k ω j hgw).trans (monotone_recordMean S k ω hw0 hj)
  have hratio : width k * (j:ℝ)/(↑(n-k.val : ℕ)+1) ≤ 2*H+1 := by
    have h := tilt_ratio_le_horizon k j hk hH hj
    rw [div_div_eq_mul_div, mul_comm] at h
    exact h
  have hw' := Nat.cast_nonneg (α := ℝ) (width k)
  have hsum : (∑ l ∈ Finset.range j, width k * P l g)/N ≤ (2*H+1)*recordMean S k ω J R := calc
    _ = ∑ l ∈ Finset.range j, width k * P l g/N := Finset.sum_div _ _ _
    _ ≤ ∑ _j ∈ Finset.range j, width k * (recordMean S k ω J R / (↑(n-k.val : ℕ)+1:ℝ)) := by
      apply Finset.sum_le_sum
      intro l hl
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hw'
      exact (div_le_div_of_nonneg_right (hp l).2 hN.le).trans ((prediction_div_le_record S k l ω hw hw0 bw).trans
        (div_le_div_of_nonneg_right (monotone_recordMean S k ω hR ((Finset.mem_range.mp hl).le.trans hj)) (by positivity)))
    _ = (width k*(j:ℝ)/(↑(n-k.val : ℕ)+1))*recordMean S k ω J R := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (recordMean_nonneg S k ω J hR)
  rw [sourceNumerator_eq_recordMean,mean_remainder_weight, div_le_iff₀ (sqrt_pos.mpr hN)]
  change |N*(_ - _) - ∑ l ∈ Finset.range j, width k * P l g| ≤ sqrt N*(_ + (2*H+1)*recordMean S k ω J R + _)*sqrt N
  rw [mul_right_comm,← sq,sq_sqrt hN.le]
  have hs0 := Finset.sum_nonneg (s := Finset.range j) (fun l _ => mul_nonneg hw' (hp l).1)
  have h0 := recordMean_nonneg S k ω j hn
  have hpos := add_nonneg (recordMean_nonneg S k ω J hw0)
    (mul_nonneg (by linarith : 0 ≤ 2*H+1) (recordMean_nonneg S k ω J hR))
  have hpred := (div_le_iff₀ hN).mp hsum
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hi hN.le,mul_nonneg hN.le h0,
      mul_nonneg hN.le (recordMean_nonneg S k ω J hw0)]
  · nlinarith [mul_le_mul_of_nonneg_left hrec hN.le,mul_nonneg hN.le (integral_nonneg (μ := M.prior) hn),
      mul_nonneg hN.le hπ,mul_nonneg hN.le (mul_nonneg (by linarith : 0 ≤ 2*H+1) (recordMean_nonneg S k ω J hR))]

/-- A measurable finite maximum dominating every positive terminal residual
assigned to one of the widths, including a choice depending on the target. -/
def sourceRemainderMaximum {ι : Type*} [Fintype ι] [Nonempty ι] (k : Width n)
    (H : ℝ) (w : ι → Point d → ℝ) (a : ℝ) (ω : Noise M k) : ℝ :=
  sqrt (population n) * (Finset.univ.sup' Finset.univ_nonempty
    (fun i => recordMean S k ω ⌈H / fraction k⌉₊ (sourceRemainderWeight S H (w i))) + a)

theorem source_le_remainderMaximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (k : Width n) (hk : fraction k ≤ 1/2) {H : ℝ} (hH : 0 ≤ H) (w : ι → Point d → ℝ) {a : ℝ}
    (hw : ∀ i, Measurable (w i)) (hb : ∀ i x, w i x ≤ 2) (ha : ∀ i, (∫ x, w i x ∂M.prior) ≤ a)
    {g : Point d → ℝ} (hg : Measurable g) (hn : 0 ≤ g) (i : ι) (hgw : g ≤ w i)
    (ω : Noise M k)
    (j : ℕ) (hj : j ≤ ⌈H / fraction k⌉₊) :
    |sourceNumerator S k g j ω| / sqrt (population n) ≤ sourceRemainderMaximum S k H w a ω := by
  apply (source_positive_remainder_le S k hk hH hg (hw i) hn hgw (hb i) ω j hj).trans
  exact mul_le_mul_of_nonneg_left (add_le_add (Finset.le_sup' (fun l => recordMean S k ω ⌈H / fraction k⌉₊ (sourceRemainderWeight S H (w l))) (Finset.mem_univ i)) (ha i)) (sqrt_nonneg _)

/-- Measurability, positivity, range and prior mean of the historical weight
in the positive terminal remainder of G3.22 and G4.17. -/
theorem sourceRemainderWeight_properties (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    {H : ℝ} (hH : 0 ≤ H)
    {w : Point d → ℝ} (hw : Measurable w) (hn : 0 ≤ w) (hb : ∀ x, w x ≤ 2) {a : ℝ}
    (ha : (∫ x, w x ∂M.prior) ≤ a) :
    let BD := 1+(2*H+1)*2^M.T
    let W := sourceRemainderWeight S H w
    Measurable W ∧ 0 ≤ W ∧ (∀ x, W x ≤ 2*BD) ∧ (∫ x, W x ∂M.prior) ≤ BD*a := by
  intro BD W
  let D := 2*H+1
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hBD : 0 ≤ BD := by dsimp [BD]; positivity
  have bw x := (abs_of_nonneg (hn x)).trans_le (hb x)
  have hR := refreshEnvelope_properties S.moves S.markov_moves hw hn bw
  refine ⟨hw.add (hR.1.const_mul D), fun x => add_nonneg (hn x) (mul_nonneg hD (hR.2.1 x)), ?_, ?_⟩
  · intro x
    have he := (le_abs_self _).trans (hR.2.2 x)
    rw [S.length_moves] at he
    change w x + D*_ ≤ 2*(1+D*2^M.T)
    nlinarith [hb x,mul_le_mul_of_nonneg_left he hD]
  · change (∫ x, w x + D*(refreshEnvelope S.moves w) x ∂M.prior) ≤ _
    rw [integral_add (.of_bound hw.aestronglyMeasurable _ (ae_of_all _ bw))
      ((Integrable.of_bound hR.1.aestronglyMeasurable _ (ae_of_all _ hR.2.2)).const_mul D),
      integral_const_mul,integral_refreshEnvelope M S.moves S.markov_moves hInv hw hn bw,S.length_moves]
    calc
      _ = BD*∫ x, w x ∂M.prior := by dsimp [D,BD]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha hBD

/-- G4.17, controlled at every moment order by the same physical terminal
majorant that bounds the positive source residual pathwise. -/
theorem lpNorm_sourceRemainderMaximum_le_order {ι : Type*} [Fintype ι] [Nonempty ι]
    (hInv : ∀ R ∈ S.moves, R.Invariant M.prior) (k : Width n) (hk : fraction k ≤ 1/2) (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) (w : ι → Point d → ℝ)
    (hw : ∀ i, Measurable (w i)) (hn : ∀ i, 0 ≤ w i) (hb : ∀ i x, w i x ≤ 2)
    {a : ℝ} (ha : ∀ i, (∫ x, w i x ∂M.prior) ≤ a) :
    let K := historyConcentrationConstant M H
    let BD := 1+(2*H+1)*2^M.T
    let N := population n
    MemLp (sourceRemainderMaximum S k H w a) p (runLaw M k) ∧
    lpNorm (sourceRemainderMaximum S k H w a) p (runLaw M k) ≤
      sqrt N*(2*K*BD*a + 2*K*BD/N*(log (Fintype.card ι)+p)+a) := by
  classical
  intro K BD N
  let μ := runLaw M k
  let J := ⌈H / fraction k⌉₊
  let W := fun i => sourceRemainderWeight S H (w i)
  let X := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => recordMean S k ω J (W i))
  have ha' : 0 ≤ a := (integral_nonneg (hn (Classical.arbitrary ι))).trans (ha _)
  have hh i := sourceRemainderWeight_properties S hInv hH (hw i) (hn i) (hb i) (ha i)
  obtain ⟨hL,hp'⟩ := recordMean_family_lpNorm_le S hInv k J p hp hH hk le_rfl W (fun i => (hh i).1)
    (fun i => (hh i).2.1) (fun i => (hh i).2.2.1) (fun i => (hh i).2.2.2)
  have h₁ : 1 ≤ (p:ENNReal) := by exact_mod_cast hp
  rw [show sourceRemainderMaximum S k H w a = sqrt N • (X + fun _ => a) from rfl]
  refine ⟨(hL.add (memLp_const a)).const_smul _,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (lpNorm_add_le hL h₁).trans
  simpa [K,BD,N,abs_of_nonneg ha',Real.norm_eq_abs,mul_assoc,mul_comm,mul_left_comm,hp.ne'] using
    add_le_add_left hp' a

end ParticleReview.Growing
