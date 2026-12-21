module

public import WordOrbit
public import PhysicalCutoffDrift
public import HistoricalBinBound

/-! # G3.39 for the actual mixed physical word orbits -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d m : ℕ}

/-- Every historical atom is dominated by the literal supremum on every run. -/
theorem recordMean_le_historicalAtomMaximum (M : Model d) (n J : ℕ)
    (ω : Noise M.toSamplerData n) {j : ℕ} (hj : j ≤ J) (a : ℝ) :
    recordMean M n ω j ({x | M.mass x = a}.indicator 1) ≤ historicalAtomMaximum M n J ω := by
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  unfold historicalAtomMaximum
  apply le_csSup (s := {v : ℝ | ∃ i ≤ J, ∃ b : ℝ, v = recordMean M n ω i ({x | M.mass x = b}.indicator 1)}) _ ⟨j,hj,a,rfl⟩
  refine ⟨1+(J:ℝ)/N,?_⟩
  rintro v ⟨i,hi,b,rfl⟩
  let f := {x | M.mass x = b}.indicator (1 : Point d → ℝ)
  have hf (x) : f x ≤ 1 := by by_cases h : M.mass x = b <;> simp [f,h]
  have hinit : (∑ z : Label n, f (ω.1 z)) ≤ N := (Finset.sum_le_sum (fun z _ => hf (ω.1 z))).trans_eq
    (by simp [N,population,Label])
  have hbirth : (∑ z ∈ Finset.range i, f (birth M.toSamplerData n ω (z+1))) ≤ (J:ℝ) := by
    apply (Finset.sum_le_sum (fun z (_ : z ∈ Finset.range i) => hf (birth M.toSamplerData n ω (z+1)))).trans
    simpa using (Nat.cast_le.mpr hi : (i:ℝ) ≤ J)
  exact add_le_add (le_of_le_of_eq (div_le_div_of_nonneg_right hinit hN.le) (div_self hN.ne'))
    (div_le_div_of_nonneg_right hbirth hN.le)

theorem historicalAtomMaximum_nonneg (M : Model d) (n J : ℕ) (ω : Noise M.toSamplerData n) :
    0 ≤ historicalAtomMaximum M n J ω :=
  (recordMean_nonneg M n ω 0 (Set.indicator_nonneg (fun _ _ => zero_le_one))).trans
    (recordMean_le_historicalAtomMaximum M n J ω (Nat.zero_le _) 0)

/-- The coefficient from the direct partial-cell comparison at the observation time. -/
def wordOrbitDriftCoefficient (H : ℝ) : ℝ := 1 + 2 * Real.exp H

/-- The row error in the same-time drift estimate, using the actual historical atom. -/
def wordOrbitDriftError (M : Model d) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  H * (Real.sqrt (population n) * historicalAtomMaximum M n ⌈population n*H⌉₊ ω +
    3 / Real.sqrt (population n))

def wordOrbitDriftErrorBound (H : ℝ) : ℝ :=
  H * (((Real.log (2*H+3)+Real.sqrt 2)/Real.sqrt 2 + 2/Real.exp 1) /
    copyExponent (2*H+1) + 3/Real.sqrt 2)

theorem wordOrbitDriftError_nonneg (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (ω : Noise M.toSamplerData n) : 0 ≤ wordOrbitDriftError M n H ω :=
  mul_nonneg hH (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (historicalAtomMaximum_nonneg ..)) (by positivity))

/-- The drift recursion needs a moment bound for the largest shell atom,
regardless of the number of distinct positions at that mass. -/
theorem wordOrbitDriftError_moments_of_atom (M : Model d) (n p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) {B : ℝ}
    (hAtom : let N := population n
             let A := fun ω => Real.sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω
             MemLp A p (runLaw M.toSamplerData n) ∧ lpNorm A p (runLaw M.toSamplerData n) ≤ B) :
    MemLp (wordOrbitDriftError M n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (wordOrbitDriftError M n H) p (runLaw M.toSamplerData n) ≤ H * (B + 3/Real.sqrt 2) := by
  let N := population n
  let μ := runLaw M.toSamplerData n
  let A := fun ω => Real.sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω
  let c := 3/Real.sqrt N
  have hA : MemLp A p μ := hAtom.1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hN : (2:ℝ) ≤ N := by dsimp [N,population]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsmall : c ≤ 3/Real.sqrt 2 := div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt hN)
  let C := fun _ : Noise M.toSamplerData n => c
  have hsum := hA.add (memLp_const (μ := μ) (p := p) c)
  change MemLp (H • (A+C)) p μ ∧ lpNorm (H • (A+C)) p μ ≤ _
  refine ⟨hsum.const_smul _, ?_⟩
  rw [lpNorm_const_smul,Real.nnnorm_of_nonneg hH]
  apply mul_le_mul_of_nonneg_left _ hH
  apply (lpNorm_add_le hA (by exact_mod_cast hp)).trans
  have hcn : lpNorm C p μ = c := by simp [hp.ne',C,Real.norm_eq_abs,abs_of_nonneg hc]
  rw [hcn]
  exact add_le_add hAtom.2 hsmall

/-- G3.39 and G4.20 using only the deterministic mass bins. -/
theorem wordOrbitDriftError_moments_bins (M : Model d) (n p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) :
    MemLp (wordOrbitDriftError M n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (wordOrbitDriftError M n H) p (runLaw M.toSamplerData n) ≤
      H * (historicalBinMomentBound M H p + 3/Real.sqrt 2) :=
  wordOrbitDriftError_moments_of_atom M n p hp hH
    ⟨(lpNorm_scaled_historicalAtomMaximum_le_bins M n p hp hH).1,
      lpNorm_scaled_historicalAtomMaximum_uniform_bins M n p hp hH⟩

/-- G3.39's row error is in L² under the actual run law, with one explicit bound
for every population. The historical-atom term uses G3.30. -/
theorem wordOrbitDriftError_moments (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    MemLp (wordOrbitDriftError M n H) 2 (runLaw M.toSamplerData n) ∧
    lpNorm (wordOrbitDriftError M n H) 2 (runLaw M.toSamplerData n) ≤ wordOrbitDriftErrorBound H := by
  simpa only [Nat.cast_ofNat,wordOrbitDriftErrorBound] using
    wordOrbitDriftError_moments_of_atom M n 2 (by decide) hH
      (B := ((Real.log (2*H+3)+Real.sqrt 2)/Real.sqrt 2 + 2/Real.exp 1) / copyExponent (2*H+1))
      ⟨by simpa using (lpNorm_scaled_historicalAtomMaximum_le M n hH).1,
        by simpa using lpNorm_scaled_historicalAtomMaximum_uniform M n hH⟩

variable (M : Model d) {F : Fin m → Point d → ℝ} [NeZero m]

theorem intervalIntegrable_wordOrbitRecord (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (k n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (wordOrbitRecord M F k n ω) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  apply IntegrableOn.mono_set (t := Icc 0 t) _ Ioc_subset_Icc_self
  apply Integrable.of_bound (C := 2*Real.sqrt (population n)*(1+t))
  · apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    exact (lowerSemicontinuous_wordOrbitRecord M hF hB k n ω ht).measurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    obtain ⟨h₀,h₁⟩ := wordOrbitRecord_bounds M hF hB k n ω hs
    exact (abs_of_nonneg h₀).trans_le h₁

omit [NeZero m] in
/-- Actual G3.39 integrand bound. The adaptive inflow prepends one letter to the
same leaf and the cutoff error prepends a cut to the constant-one leaf. -/
theorem abs_recordPredictiveDrift_wordOrbit_le (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1)
    {k n : ℕ} (z : WordOrbitIndex m k) (ω : Noise M.toSamplerData n) {t H : ℝ}
    (ht : t ∈ Icc 0 H) :
    |recordPredictiveDrift M H n ω t (wordOrbitTest M F z)| ≤
      wordOrbitDriftCoefficient H * wordOrbitRecord M F (k+1) n ω t +
      (Real.sqrt (population n) * historicalAtomMaximum M n ⌈population n*H⌉₊ ω + 3 / Real.sqrt (population n)) := by
  let R := wordOrbitRecord M F (k+1) n ω t
  let j := completed n t
  let q := currentMass M n ω j
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hj : j ≤ ⌈N*H⌉₊ := (Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left ht.2 hN.le))
  have hq : q ∈ Icc 0 1 := by
    have he : M.mass (deleted M.toSamplerData n ω (j+1)) = q :=
      ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt n ω j
    rw [← he]
    exact ⟨ENNReal.toReal_nonneg,(M.mass_lt_one _).le⟩
  let w : WordOrbitIndex m (k+1) := ⟨z.1, WordOp.inflow ⟨q,hq⟩ :: z.2.val, Nat.succ_le_succ z.2.2⟩
  have hInfl : |centeredRecord M n ω t (cutTest M q (replacementTest M q (wordOrbitTest M F z)))| ≤ R :=
    le_wordOrbitRecord M hF hB ω ht.1 w
  have hCut : strictCutError M n ω t ≤ R := by
    apply ciSup_le
    intro a
    let v : WordOrbitIndex m (k+1) := ⟨i₁,[.cut a],Nat.succ_le_succ (Nat.zero_le _)⟩
    simpa only [v, wordOrbitTest,wordTest,h₁] using le_wordOrbitRecord M hF hB ω ht.1 v
  have hR : 0 ≤ R := (abs_nonneg _).trans hInfl
  have ha := recordMean_le_historicalAtomMaximum M n _ ω hj q
  have hfrac : N*t-j ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le
  obtain ⟨hm,hb⟩ := wordOrbitTest_properties M hF hB z
  have h := abs_recordPredictiveDrift_le M n ω ht hm hb
  simp only [mul_one] at h
  apply h.trans
  have hcut' := (mul_le_mul_of_nonneg_left hCut (by positivity : 0 ≤ 2*Real.exp t)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) (by norm_num)) hR)
  have hfrac' := div_le_div_of_nonneg_right (add_le_add_right hfrac 2) (Real.sqrt_nonneg N)
  have hatom := mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg N)
  change _ ≤ (1 + 2*Real.exp H)*R + _
  linarith only [hInfl,hcut',hatom,hfrac']

/-- The physical depth recursion on each actual run, simultaneously in depth and
time. The bound includes the historical atom through the ceiling event. -/
theorem wordOrbitRecord_drift_recursion (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1) (k n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) :
    wordOrbitRecord M F k n ω t ≤ (wordOrbitSource M F k n H ω + wordOrbitDriftError M n H ω) +
      wordOrbitDriftCoefficient H * ∫ s in 0..t, wordOrbitRecord M F (k+1) n ω s := by
  let E := Real.sqrt (population n)*historicalAtomMaximum M n ⌈population n*H⌉₊ ω + 3/Real.sqrt (population n)
  let b := wordOrbitDriftCoefficient H
  let R := wordOrbitRecord M F (k+1) n ω
  have hE : 0 ≤ E := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (historicalAtomMaximum_nonneg ..)) (by positivity)
  have hI : IntervalIntegrable R volume 0 t := intervalIntegrable_wordOrbitRecord M hF hB _ _ ω ht.1
  apply ciSup_le
  intro z
  let f := wordOrbitTest M F z
  obtain ⟨hm,hb⟩ := wordOrbitTest_properties M hF hB z
  let D := fun s => recordPredictiveDrift M H n ω s f
  have hrec : centeredRecord M n ω t f = interpolatedSource M.toSamplerData n f ω t + ∫ s in 0..t, D s :=
    centeredRecord_eq_initial_add_noise_add_drift M ht n ω hm hb
  have hsource := (le_source_sup_unit _ n ω ht hb).trans (le_wordOrbitSource M hF hB ω (ht.1.trans ht.2) z)
  have hD : IntervalIntegrable D volume 0 t := intervalIntegrable_recordPredictiveDrift M n ω ht hm hb
  have hd : |∫ s in 0..t, D s| ≤ b*(∫ s in 0..t, R s) + H*E := by
    apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    apply (intervalIntegral.integral_mono_on ht.1 hD.abs ((hI.const_mul b).add intervalIntegrable_const)
      (fun s hs => abs_recordPredictiveDrift_wordOrbit_le M hF hB i₁ h₁ z ω ⟨hs.1,hs.2.trans ht.2⟩)).trans
    rw [intervalIntegral.integral_add (hI.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right ht.2 hE) _
  change |centeredRecord M n ω t f| ≤ _
  rw [hrec]
  exact (abs_add_le ..).trans ((add_le_add hsource hd).trans_eq (by change _ = (_ + H*E) + b*(∫ s in 0..t, R s); ring))

end NestedSampling
