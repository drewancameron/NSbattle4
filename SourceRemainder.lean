module

public import SourceFamilyMaximum
public import BirthPredictionMass
public import SimplexL2

/-! # The positive terminal bracket remainder on the physical row (G3.22) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped BigOperators NNReal ENNReal
namespace NestedSampling
variable {d : ℕ}

/-- Finite measure for the prediction after the deletion order is revealed, at every run. -/
theorem isFiniteMeasure_survivorBirthMeasure (D : SamplerData d) (n k : ℕ) (ω : Noise D n) :
    IsFiniteMeasure (survivorBirthMeasure D n k ω) := by
  let (v : ℝ) : ProbabilityTheory.IsMarkovKernel (metropolisKernel D v ^ D.T) := kernelPower_markov _ _
  unfold survivorBirthMeasure
  infer_instance

/-- The physical interpolated source is linear on bounded Borel representatives. -/
theorem interpolatedSource_sub (D : SamplerData d) (n : ℕ) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C) (ω : Noise D n) (t : ℝ) :
    interpolatedSource D n (f-g) ω t = interpolatedSource D n f ω t - interpolatedSource D n g ω t := by
  have bi {μ : Measure (Point d)} [IsFiniteMeasure μ] :
      Integrable f μ ∧ Integrable g μ :=
    ⟨.of_bound hf.aestronglyMeasurable _ (ae_of_all _ bf),.of_bound hg.aestronglyMeasurable _ (ae_of_all _ bg)⟩
  have bs (x) : |(f-g) x| ≤ B+C := (abs_sub _ _).trans (add_le_add (bf _) (bg _))
  have hsub (j : ℕ) : birthInnovation D n j (f-g) ω = birthInnovation D n j f ω - birthInnovation D n j g ω := by
    let : IsFiniteMeasure (survivorBirthMeasure D n j ω) := isFiniteMeasure_survivorBirthMeasure _ _ _ _
    simp only [birthInnovation,Pi.sub_apply,← integral_survivorBirthMeasure D n j ω (hf.sub hg) bs,
      ← integral_survivorBirthMeasure D n j ω hf bf,← integral_survivorBirthMeasure D n j ω hg bg,
      integral_sub (bi (μ := survivorBirthMeasure D n j ω)).1 bi.2]
    ring
  simp only [interpolatedSource, birthNoiseAt,birthNoiseSum,liveMean, hsub,
    integral_sub (bi (μ := D.prior)).1 bi.2,Pi.sub_apply,Finset.sum_sub_distrib]
  ring

/-- The deterministic test (I + D R)w used in the ceiling-event historical record. -/
def sourceRemainderWeight (M : Model d) (H : ℝ) (w : Point d → ℝ) (x : Point d) : ℝ :=
  w x + (2*H+1)*((attemptEnvelope M)^[M.T] w) x

private theorem mean_mono_test (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) {f g : Point d → ℝ} (h : f ≤ g) : recordMean M n ω j f ≤ recordMean M n ω j g := by
  unfold recordMean liveMean population
  apply add_le_add <;> apply div_le_div_of_nonneg_right _ (by positivity) <;>
    exact Finset.sum_le_sum fun _ _ => h _

private theorem mean_remainder_weight (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) (w : Point d → ℝ) (H : ℝ) :
    recordMean M n ω j (sourceRemainderWeight M H w) =
      recordMean M n ω j w + (2*H+1)*recordMean M n ω j ((attemptEnvelope M)^[M.T] w) := by
  simp only [recordMean,liveMean,sourceRemainderWeight,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

/-- Exact expression using completed births and their own survivor predictions. -/
theorem sourceNumerator_eq_recordMean (M : Model d) (n k : ℕ) (g : Point d → ℝ)
    (ω : Noise M.toSamplerData n) :
    sourceNumerator M.toSamplerData n g k ω =
      population n * (recordMean M n ω k g - ∫ x, g x ∂M.prior) -
        ∑ j ∈ Finset.range k, survivorBirthMean M.toSamplerData (live M.toSamplerData n ω j) (ω.2 j).1 g := by
  have hN : (n:ℝ)+2 ≠ 0 := by positivity
  simp only [sourceNumerator, birthNoiseSum, birthInnovation, recordMean, liveMean,live,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Label, Fintype.card_fin, nsmul_eq_mul]
  unfold population
  push_cast
  field_simp
  ring

/-- A positive final width dominates every smaller nonnegative payoff at once.
The maximum observed time may lie inside the last event cell. -/
theorem interpolatedSource_positive_remainder_le (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {g w : Point d → ℝ} (hg : Measurable g) (hw : Measurable w) (hn : 0 ≤ g) (hgw : g ≤ w)
    {B : ℝ} (hb : ∀ x, w x ≤ B) (ω : Noise M.toSamplerData n) :
    supError H (interpolatedSource M.toSamplerData n g) ω ≤
      sqrt (population n)*(recordMean M n ω ⌈population n*H⌉₊ (sourceRemainderWeight M H w) +
        ∫ x, w x ∂M.prior) := by
  let N := population n
  let J := ⌈N*H⌉₊
  let R := (attemptEnvelope M)^[M.T] w
  let P (j : ℕ) (f : Point d → ℝ) := survivorBirthMean M.toSamplerData (live M.toSamplerData n ω j) (ω.2 j).1 f
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hw0 : 0 ≤ w := hn.trans hgw
  have bg (x) := (abs_of_nonneg (hn x)).trans_le ((hgw x).trans (hb x))
  have bw (x) := (abs_of_nonneg (hw0 x)).trans_le (hb x)
  have hR := (iterate_attemptEnvelope_properties M M.T hw hw0 bw).2.1
  have hi : (∫ x, g x ∂M.prior) ≤ ∫ x, w x ∂M.prior := integral_mono_of_nonneg
    (ae_of_all _ hn) (.of_bound hw.aestronglyMeasurable B (ae_of_all _ bw)) (ae_of_all _ hgw)
  have hπ := integral_nonneg (μ := M.prior) hw0
  have hp (j : ℕ) : 0 ≤ P j g ∧ P j g ≤ P j w := by
    let μ := survivorBirthMeasure M.toSamplerData n j ω
    let : IsFiniteMeasure μ := isFiniteMeasure_survivorBirthMeasure _ _ _ _
    dsimp only [P]
    rw [← integral_survivorBirthMeasure _ _ _ _ hg bg, ← integral_survivorBirthMeasure _ _ _ _ hw bw]
    exact ⟨integral_nonneg hn,integral_mono_of_nonneg (ae_of_all μ hn)
      (.of_bound hw.aestronglyMeasurable B (ae_of_all μ bw)) (ae_of_all μ hgw)⟩
  apply source_sup_le_of_knots M.toSamplerData n hH g ω
  intro k hk
  have hrec := (mean_mono_test M n ω k hgw).trans (monotone_recordMean M n ω hw0 hk)
  have hratio : (k:ℝ)/(n+1) ≤ 2*H+1 := by
    have hj := (Nat.cast_le (α := ℝ)).mpr hk
    apply (div_le_iff₀ (by positivity : 0 < (n+1:ℝ))).mpr
    apply (hj.trans (Nat.ceil_lt_add_one (mul_nonneg hN.le hH)).le).trans
    dsimp [N,population]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hH, Nat.cast_nonneg (α := ℝ) n]
  have hsum : (∑ j ∈ Finset.range k, P j g)/N ≤ (2*H+1)*recordMean M n ω J R := calc
    _ = ∑ j ∈ Finset.range k, P j g/N := Finset.sum_div _ _ _
    _ ≤ ∑ _j ∈ Finset.range k, recordMean M n ω J R / (n+1:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (div_le_div_of_nonneg_right (hp j).2 hN.le).trans ((survivorBirthMean_div_le_record M n j ω hw hw0 bw).trans
        (div_le_div_of_nonneg_right (monotone_recordMean M n ω hR ((Finset.mem_range.mp hj).le.trans hk)) (by positivity)))
    _ = ((k:ℝ)/(n+1))*recordMean M n ω J R := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (recordMean_nonneg M n ω J hR)
  rw [sourceNumerator_eq_recordMean,mean_remainder_weight, div_le_iff₀ (sqrt_pos.mpr hN)]
  change |N*(_ - _) - ∑ j ∈ Finset.range k, P j g| ≤ sqrt N*(_ + (2*H+1)*recordMean M n ω J R + _)*sqrt N
  rw [mul_right_comm,← sq,sq_sqrt hN.le]
  have hs0 := Finset.sum_nonneg (s := Finset.range k) (fun j _ => (hp j).1)
  have h0 := recordMean_nonneg M n ω k hn
  have hpos := add_nonneg (recordMean_nonneg M n ω J hw0)
    (mul_nonneg (by linarith : 0 ≤ 2*H+1) (recordMean_nonneg M n ω J hR))
  have hpred := (div_le_iff₀ hN).mp hsum
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hi hN.le,mul_nonneg hN.le h0,
      mul_nonneg hN.le (recordMean_nonneg M n ω J hw0)]
  · nlinarith [mul_le_mul_of_nonneg_left hrec hN.le,mul_nonneg hN.le (integral_nonneg (μ := M.prior) hn),
      mul_nonneg hN.le hπ,mul_nonneg hN.le (mul_nonneg (by linarith : 0 ≤ 2*H+1) (recordMean_nonneg M n ω J hR))]

/-- A measurable finite maximum dominating every positive terminal residual
assigned to one of the widths, including a choice depending on the target. -/
def sourceRemainderMaximum {ι : Type*} [Fintype ι] [Nonempty ι] (M : Model d) (n : ℕ)
    (H : ℝ) (w : ι → Point d → ℝ) (a : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  sqrt (population n) * (Finset.univ.sup' Finset.univ_nonempty
    (fun i => recordMean M n ω ⌈population n*H⌉₊ (sourceRemainderWeight M H (w i))) + a)

theorem interpolatedSource_le_remainderMaximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) (w : ι → Point d → ℝ) {a : ℝ}
    (hw : ∀ i, Measurable (w i)) (hb : ∀ i x, w i x ≤ 2) (ha : ∀ i, (∫ x, w i x ∂M.prior) ≤ a)
    {g : Point d → ℝ} (hg : Measurable g) (hn : 0 ≤ g) (i : ι) (hgw : g ≤ w i)
    (ω : Noise M.toSamplerData n) :
    supError H (interpolatedSource M.toSamplerData n g) ω ≤ sourceRemainderMaximum M n H w a ω := by
  apply (interpolatedSource_positive_remainder_le M n hH hg (hw i) hn hgw (hb i) ω).trans
  exact mul_le_mul_of_nonneg_left (add_le_add (Finset.le_sup' (fun j => recordMean M n ω ⌈population n*H⌉₊ (sourceRemainderWeight M H (w j))) (Finset.mem_univ i)) (ha i)) (sqrt_nonneg _)

/-- Measurability, positivity, range and prior mean of the historical weight
in the positive terminal remainder of G3.22 and G4.17. -/
theorem sourceRemainderWeight_properties (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {w : Point d → ℝ} (hw : Measurable w) (hn : 0 ≤ w) (hb : ∀ x, w x ≤ 2) {a : ℝ}
    (ha : (∫ x, w x ∂M.prior) ≤ a) :
    let BD := 1+(2*H+1)*2^M.T
    let W := sourceRemainderWeight M H w
    Measurable W ∧ 0 ≤ W ∧ (∀ x, W x ≤ 2*BD) ∧ (∫ x, W x ∂M.prior) ≤ BD*a := by
  intro BD W
  let D := 2*H+1
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hBD : 0 ≤ BD := by dsimp [BD]; positivity
  have bw x := (abs_of_nonneg (hn x)).trans_le (hb x)
  have hR := iterate_attemptEnvelope_properties M M.T hw hn bw
  refine ⟨hw.add (hR.1.const_mul D), fun x => add_nonneg (hn x) (mul_nonneg hD (hR.2.1 x)), ?_, ?_⟩
  · intro x
    have he := (le_abs_self _).trans (hR.2.2 x)
    change w x + D*_ ≤ 2*(1+D*2^M.T)
    nlinarith [hb x,mul_le_mul_of_nonneg_left he hD]
  · change (∫ x, w x + D*((attemptEnvelope M)^[M.T] w) x ∂M.prior) ≤ _
    rw [integral_add (.of_bound hw.aestronglyMeasurable _ (ae_of_all _ bw))
      ((Integrable.of_bound hR.1.aestronglyMeasurable _ (ae_of_all _ hR.2.2)).const_mul D),
      integral_const_mul,integral_iterate_attemptEnvelope M M.T hw hn bw]
    calc
      _ = BD*∫ x, w x ∂M.prior := by dsimp [D,BD]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha hBD

/-- G3.11 applied to the terminal weights of G3.22. Its prior mean, its range
and the logarithmic family count are taken before the choice of an endpoint. -/
theorem lpNorm_sourceRemainderMaximum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) (w : ι → Point d → ℝ)
    (hw : ∀ i, Measurable (w i)) (hn : ∀ i, 0 ≤ w i) (hb : ∀ i x, w i x ≤ 2)
    {a : ℝ} (ha : ∀ i, (∫ x, w i x ∂M.prior) ≤ a) :
    let K := historyConcentrationConstant M H
    let BD := 1+(2*H+1)*2^M.T
    let N := population n
    MemLp (sourceRemainderMaximum M n H w a) 2 (runLaw M.toSamplerData n) ∧
    lpNorm (sourceRemainderMaximum M n H w a) 2 (runLaw M.toSamplerData n) ≤
      sqrt N*(2*K*BD*a + 2*K*BD/N*(log (Fintype.card ι)+2)+a) := by
  classical
  intro K BD N
  let μ := runLaw M.toSamplerData n
  let J := ⌈N*H⌉₊
  let W := fun i => sourceRemainderWeight M H (w i)
  let X := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => recordMean M n ω J (W i))
  have hBD : 0 < BD := by dsimp [BD]; positivity
  have ha0 : 0 ≤ a := (integral_nonneg (hn (Classical.arbitrary ι))).trans (ha _)
  have hwgt i := sourceRemainderWeight_properties M hH (hw i) (hn i) (hb i) (ha i)
  have hmW i : Measurable (W i) := (hwgt i).1
  have hW i : 0 ≤ W i := (hwgt i).2.1
  have bW i x : W i x ≤ 2*BD := (hwgt i).2.2.1 x
  have hiW i : (∫ x, W i x ∂M.prior) ≤ BD*a := (hwgt i).2.2.2
  obtain ⟨hI,hroot⟩ := recordMean_family_root_second_moment_le M n J hH le_rfl W hmW hW
    (show 0 < 2*BD by positivity) bW hiW
  have hm : Measurable X := by
    change Measurable (fun ω => Finset.univ.sup' _ (fun i => recordMean M n ω J (W i)))
    have hmj (i : ι) : Measurable (fun ω => recordMean M n ω J (W i)) := by
      simp only [recordMean,liveMean,live]
      apply Measurable.add
      · exact (Finset.measurable_fun_sum _ fun j _ => (hmW i).comp ((measurable_pi_apply j).comp measurable_fst)).div_const _
      · exact (Finset.measurable_fun_sum _ fun j _ => (hmW i).comp (measurable_birth _ _ _)).div_const _
    convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hmj i) using 1
    ext ω
    exact (Finset.sup'_apply Finset.univ_nonempty (fun i ω => recordMean M n ω J (W i)) ω).symm
  have hmem : MemLp X 2 μ := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hI
  have hr : lpNorm X 2 μ ≤ 2*K*(BD*a)+K*(2*BD)/N*(log (Fintype.card ι)+2) := by
    rw [← sqrt_sq lpNorm_nonneg,lpNorm_two_sq_eq_integral_sq μ hm]
    exact hroot
  have heq : sourceRemainderMaximum M n H w a = sqrt N • (X + fun _ => a) := rfl
  rw [heq]
  refine ⟨(hmem.add (memLp_const a)).const_smul _,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (lpNorm_add_le hmem (by norm_num)).trans
  simpa [abs_of_nonneg ha0,Real.norm_eq_abs,mul_assoc,mul_comm,mul_left_comm] using
    add_le_add_left hr a

end NestedSampling
