module

public import ParticleAdaptiveHigherMoments
public import ParticleAdaptiveTail

/-! # G4.17 for the source of an adaptive row

The whole final bracket is controlled pathwise using the ceiling event,
the survivor denominator and the deterministic envelope for all selected walks. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- The physical interpolated source is linear on bounded Borel representatives. -/
theorem interpolatedSource_sub (n : ℕ) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C) (ω : Noise M.toSamplerData n) (t : ℝ) :
    S.interpolatedSource n (f-g) ω t = S.interpolatedSource n f ω t - S.interpolatedSource n g ω t := by
  have bi {μ : Measure (Point d)} [IsFiniteMeasure μ] :
      Integrable f μ ∧ Integrable g μ :=
    ⟨.of_bound hf.aestronglyMeasurable _ (ae_of_all _ bf),.of_bound hg.aestronglyMeasurable _ (ae_of_all _ bg)⟩
  have bs (x) : |(f-g) x| ≤ B+C := (abs_sub _ _).trans (add_le_add (bf _) (bg _))
  have hsub (j : ℕ) : S.birthInnovation n j (f-g) ω = S.birthInnovation n j f ω - S.birthInnovation n j g ω := by
    simp only [birthInnovation,Pi.sub_apply,S.predict_eq_integral n j (hf.sub hg) bs,
      S.predict_eq_integral n j hf bf,S.predict_eq_integral n j hg bg,
      integral_sub (bi (μ := S.survivorKernel n j (S.live n ω j,(ω.2 j).1))).1 bi.2]
    ring
  simp only [interpolatedSource, birthNoiseAt,birthNoiseSum,liveMean, hsub,
    integral_sub (bi (μ := M.prior)).1 bi.2,Pi.sub_apply,Finset.sum_sub_distrib]
  ring

/-- The deterministic test (I + D R)w used in the ceiling-event historical record. -/
def sourceRemainderWeight {H : ℝ} (A : S.Envelope H) (w : Point d → ℝ) (x : Point d) : ℝ :=
  w x + (2*H+1)*(A.op w) x

private theorem mean_mono_test (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) {f g : Point d → ℝ} (h : f ≤ g) : S.recordMean n ω j f ≤ S.recordMean n ω j g := by
  unfold recordMean liveMean population
  apply add_le_add <;> apply div_le_div_of_nonneg_right _ (by positivity) <;>
    exact Finset.sum_le_sum fun _ _ => h _

private theorem mean_remainder_weight (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) (w : Point d → ℝ) {H : ℝ} (A : S.Envelope H) :
    S.recordMean n ω j (S.sourceRemainderWeight A w) =
      S.recordMean n ω j w + (2*H+1)*S.recordMean n ω j (A.op w) := by
  simp only [recordMean,liveMean,sourceRemainderWeight,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

/-- Exact expression using completed births and their own survivor predictions. -/
theorem sourceNumerator_eq_recordMean (n k : ℕ) (g : Point d → ℝ)
    (ω : Noise M.toSamplerData n) :
    S.sourceNumerator n g k ω =
      population n * (S.recordMean n ω k g - ∫ x, g x ∂M.prior) -
        ∑ j ∈ Finset.range k, S.predict n j g ω := by
  have hN : (n:ℝ)+2 ≠ 0 := by positivity
  simp only [sourceNumerator, birthNoiseSum, birthInnovation, recordMean, liveMean,live,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Label, Fintype.card_fin, nsmul_eq_mul]
  unfold population
  push_cast
  field_simp
  ring

/-- A positive final width dominates every smaller nonnegative payoff at once.
The maximum observed time may lie inside the last event cell. -/
theorem interpolatedSource_positive_remainder_le (n : ℕ) {H : ℝ} (A : S.Envelope H) (hH : 0 ≤ H)
    {g w : Point d → ℝ} (hg : Measurable g) (hw : Measurable w) (hn : 0 ≤ g) (hgw : g ≤ w)
    {B : ℝ} (hb : ∀ x, w x ≤ B) (ω : Noise M.toSamplerData n) :
    supError H (S.interpolatedSource n g) ω ≤
      sqrt (population n)*(S.recordMean n ω ⌈population n*H⌉₊ (S.sourceRemainderWeight A w) +
        ∫ x, w x ∂M.prior) := by
  let N := population n
  let J := ⌈N*H⌉₊
  let R := A.op w
  let P (j : ℕ) (f : Point d → ℝ) := S.predict n j f ω
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hw0 : 0 ≤ w := hn.trans hgw
  have bg (x) := (abs_of_nonneg (hn x)).trans_le ((hgw x).trans (hb x))
  have bw (x) := (abs_of_nonneg (hw0 x)).trans_le (hb x)
  have hR := (A.properties hw hw0 bw).2.1
  have hi : (∫ x, g x ∂M.prior) ≤ ∫ x, w x ∂M.prior := integral_mono_of_nonneg
    (ae_of_all _ hn) (.of_bound hw.aestronglyMeasurable B (ae_of_all _ bw)) (ae_of_all _ hgw)
  have hπ := integral_nonneg (μ := M.prior) hw0
  have hp (j : ℕ) : 0 ≤ P j g ∧ P j g ≤ P j w := by
    let μ := S.survivorKernel n j (S.live n ω j,(ω.2 j).1)
    dsimp only [P]
    rw [S.predict_eq_integral n j hg bg, S.predict_eq_integral n j hw bw]
    exact ⟨integral_nonneg hn,integral_mono_of_nonneg (ae_of_all μ hn)
      (.of_bound hw.aestronglyMeasurable B (ae_of_all μ bw)) (ae_of_all μ hgw)⟩
  apply S.source_sup_le_of_knots n hH g ω
  intro k hk
  have hrec := (S.mean_mono_test n ω k hgw).trans (S.monotone_recordMean n ω hw0 hk)
  have hratio : (k:ℝ)/(n+1) ≤ 2*H+1 := by
    have hj := (Nat.cast_le (α := ℝ)).mpr hk
    apply (div_le_iff₀ (by positivity : 0 < (n+1:ℝ))).mpr
    apply (hj.trans (Nat.ceil_lt_add_one (mul_nonneg hN.le hH)).le).trans
    dsimp [N,population]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hH, Nat.cast_nonneg (α := ℝ) n]
  have hsum : (∑ j ∈ Finset.range k, P j g)/N ≤ (2*H+1)*S.recordMean n ω J R := calc
    _ = ∑ j ∈ Finset.range k, P j g/N := Finset.sum_div _ _ _
    _ ≤ ∑ _j ∈ Finset.range k, S.recordMean n ω J R / (n+1:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (div_le_div_of_nonneg_right (hp j).2 hN.le).trans ((S.survivorRefreshMean_div_le_record A n j
        (preBirth_le_completed ((Finset.mem_range.mp hj).trans_le hk)) ω hw hw0 bw).trans
        (div_le_div_of_nonneg_right (S.monotone_recordMean n ω hR ((Finset.mem_range.mp hj).le.trans hk)) (by positivity)))
    _ = ((k:ℝ)/(n+1))*S.recordMean n ω J R := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (S.recordMean_nonneg n ω J hR)
  rw [sourceNumerator_eq_recordMean,mean_remainder_weight, div_le_iff₀ (sqrt_pos.mpr hN)]
  change |N*(_ - _) - ∑ j ∈ Finset.range k, P j g| ≤ sqrt N*(_ + (2*H+1)*S.recordMean n ω J R + _)*sqrt N
  rw [mul_right_comm,← sq,sq_sqrt hN.le]
  have hs0 := Finset.sum_nonneg (s := Finset.range k) (fun j _ => (hp j).1)
  have h0 := S.recordMean_nonneg n ω k hn
  have hpos := add_nonneg (S.recordMean_nonneg n ω J hw0)
    (mul_nonneg (by linarith : 0 ≤ 2*H+1) (S.recordMean_nonneg n ω J hR))
  have hpred := (div_le_iff₀ hN).mp hsum
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hi hN.le,mul_nonneg hN.le h0,
      mul_nonneg hN.le (S.recordMean_nonneg n ω J hw0)]
  · nlinarith [mul_le_mul_of_nonneg_left hrec hN.le,mul_nonneg hN.le (integral_nonneg (μ := M.prior) hn),
      mul_nonneg hN.le hπ,mul_nonneg hN.le (mul_nonneg (by linarith : 0 ≤ 2*H+1) (S.recordMean_nonneg n ω J hR))]

/-- A measurable finite maximum dominating every positive terminal residual
assigned to one of the widths, including a choice depending on the target. -/
def sourceRemainderMaximum {ι : Type*} [Fintype ι] [Nonempty ι] (n : ℕ)
    {H : ℝ} (A : S.Envelope H) (w : ι → Point d → ℝ) (a : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  sqrt (population n) * (Finset.univ.sup' Finset.univ_nonempty
    (fun i => S.recordMean n ω ⌈population n*H⌉₊ (S.sourceRemainderWeight A (w i))) + a)

theorem interpolatedSource_le_remainderMaximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) {H : ℝ} (A : S.Envelope H) (hH : 0 ≤ H) (w : ι → Point d → ℝ) {a : ℝ}
    (hw : ∀ i, Measurable (w i)) (hb : ∀ i x, w i x ≤ 2) (ha : ∀ i, (∫ x, w i x ∂M.prior) ≤ a)
    {g : Point d → ℝ} (hg : Measurable g) (hn : 0 ≤ g) (i : ι) (hgw : g ≤ w i)
    (ω : Noise M.toSamplerData n) :
    supError H (S.interpolatedSource n g) ω ≤ S.sourceRemainderMaximum n A w a ω := by
  apply (S.interpolatedSource_positive_remainder_le n A hH hg (hw i) hn hgw (hb i) ω).trans
  exact mul_le_mul_of_nonneg_left (add_le_add (Finset.le_sup' (fun j => S.recordMean n ω ⌈population n*H⌉₊ (S.sourceRemainderWeight A (w j))) (Finset.mem_univ i)) (ha i)) (sqrt_nonneg _)

/-- Measurability, positivity, range and prior mean of the historical weight
in the positive terminal remainder of G3.22 and G4.17. -/
theorem sourceRemainderWeight_properties {H : ℝ} (A : S.Envelope H)
    (hH : 0 ≤ H)
    {w : Point d → ℝ} (hw : Measurable w) (hn : 0 ≤ w) (hb : ∀ x, w x ≤ 2) {a : ℝ}
    (ha : (∫ x, w x ∂M.prior) ≤ a) :
    let BD := 1+(2*H+1)*A.L
    let W := S.sourceRemainderWeight A w
    Measurable W ∧ 0 ≤ W ∧ (∀ x, W x ≤ 2*BD) ∧ (∫ x, W x ∂M.prior) ≤ BD*a := by
  intro BD W
  let D := 2*H+1
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have := A.pos
  have hBD : 0 ≤ BD := by dsimp [BD]; positivity
  have bw x := (abs_of_nonneg (hn x)).trans_le (hb x)
  have hR := A.properties hw hn bw
  refine ⟨hw.add (hR.1.const_mul D), fun x => add_nonneg (hn x) (mul_nonneg hD (hR.2.1 x)), ?_, ?_⟩
  · intro x
    have he := (le_abs_self _).trans (hR.2.2.1 x)
    change w x + D*_ ≤ 2*(1+D*A.L)
    nlinarith [hb x,mul_le_mul_of_nonneg_left he hD]
  · change (∫ x, w x + D*(A.op w) x ∂M.prior) ≤ _
    rw [integral_add (.of_bound hw.aestronglyMeasurable _ (ae_of_all _ bw))
      ((Integrable.of_bound hR.1.aestronglyMeasurable _ (ae_of_all _ hR.2.2.1)).const_mul D),
      integral_const_mul]
    calc
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hR.2.2.2 hD) _
      _ = BD*∫ x, w x ∂M.prior := by dsimp [D,BD]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha hBD

/-- G4.17, controlled at every moment order by the same physical terminal
majorant that bounds the positive source residual pathwise. -/
theorem lpNorm_sourceRemainderMaximum_le_order {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : ℝ} (A : S.Envelope H) (n p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) (w : ι → Point d → ℝ)
    (hw : ∀ i, Measurable (w i)) (hn : ∀ i, 0 ≤ w i) (hb : ∀ i x, w i x ≤ 2)
    {a : ℝ} (ha : ∀ i, (∫ x, w i x ∂M.prior) ≤ a) :
    let K := A.constant
    let BD := 1+(2*H+1)*A.L
    let N := population n
    MemLp (S.sourceRemainderMaximum n A w a) p (runLaw M.toSamplerData n) ∧
    lpNorm (S.sourceRemainderMaximum n A w a) p (runLaw M.toSamplerData n) ≤
      sqrt N*(2*K*BD*a + 2*K*BD/N*(log (Fintype.card ι)+p)+a) := by
  classical
  intro K BD N
  let μ := runLaw M.toSamplerData n
  let J := ⌈N*H⌉₊
  let W := fun i => S.sourceRemainderWeight A (w i)
  let X := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => S.recordMean n ω J (W i))
  have ha' : 0 ≤ a := (integral_nonneg (hn (Classical.arbitrary ι))).trans (ha _)
  have hh i := S.sourceRemainderWeight_properties A hH (hw i) (hn i) (hb i) (ha i)
  obtain ⟨hL,hp'⟩ := S.recordMean_family_lpNorm_le A n J p hp hH le_rfl W (fun i => (hh i).1)
    (fun i => (hh i).2.1) (fun i => (hh i).2.2.1) (fun i => (hh i).2.2.2)
  have h₁ : 1 ≤ (p:ENNReal) := by exact_mod_cast hp
  rw [show S.sourceRemainderMaximum n A w a = sqrt N • (X + fun _ => a) from rfl]
  refine ⟨(hL.add (memLp_const a)).const_smul _,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (lpNorm_add_le hL h₁).trans
  simpa [K,BD,N,abs_of_nonneg ha',Real.norm_eq_abs,mul_assoc,mul_comm,mul_left_comm,hp.ne'] using
    add_le_add_left hp' a

/-- Absolute source evaluations lie below the actual supremum even on the final fractional cell. -/
theorem abs_interpolatedSource_le_supError (n : ℕ) {H : ℝ}
    (f : Point d → ℝ) (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    |S.interpolatedSource n f ω t| ≤ supError H (S.interpolatedSource n f) ω := by
  obtain ⟨i,j,a,ha,he⟩ := S.interpolatedSource_knots n f H
  let X (j : Fin (⌈population n*H⌉₊+1)) := |S.sourceNumerator n f j ω / sqrt (population n)|
  apply le_ciSup (f := fun t : ClockInterval H => |S.interpolatedSource n f ω t|) _ t
  refine ⟨Finset.univ.sup' Finset.univ_nonempty X, forall_mem_range.mpr fun s => ?_⟩
  rw [he]
  exact abs_convex_grid_le (ha s) (Finset.le_sup' X (Finset.mem_univ _))
    (Finset.le_sup' X (Finset.mem_univ _))

def sourceTestMaximum {β : Type*} [Fintype β] [Nonempty β]
    (n : ℕ) (H : ℝ) (f : β → Point d → ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => supError H (S.interpolatedSource n (f i)) ω)

theorem abs_le_sourceTestMaximum {β : Type*} [Fintype β] [Nonempty β]
    (n : ℕ) {H : ℝ} (f : β → Point d → ℝ) (i : β)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    |S.interpolatedSource n (f i) ω t| ≤ S.sourceTestMaximum n H f ω :=
  (S.abs_interpolatedSource_le_supError n (f i) ω t).trans (Finset.le_sup' (fun j => supError H (S.interpolatedSource n (f j)) ω) (Finset.mem_univ i))

end ParticleReview.AdaptiveRule
