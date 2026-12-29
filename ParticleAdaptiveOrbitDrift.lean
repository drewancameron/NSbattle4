module

public import ParticleAdaptiveOrbit
public import ParticleAdaptivePhysicalDrift
public import ParticleAdaptiveBinBound
public import WordOrbitDrift

/-! # Mixed-word drift recursion on adaptive rows

For G3.39 compare at the observation time itself. The extra partial cell
costs at most one label. The mass bin estimate covers the whole tied shell.
At each cell the chosen walk supplies the new outer letter, leaving all
inner walk parameters free.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)

/-- The row error in the same-time drift estimate, using the actual historical atom. -/
def wordOrbitDriftError (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  H * (Real.sqrt (population n) * S.historicalAtomMaximum n ⌈population n*H⌉₊ ω +
    3 / Real.sqrt (population n))

theorem wordOrbitDriftError_nonneg (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (ω : Noise M.toSamplerData n) : 0 ≤ S.wordOrbitDriftError n H ω :=
  mul_nonneg hH (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (S.historicalAtomMaximum_nonneg ..)) (by positivity))

/-- The drift recursion needs a moment bound for the largest shell atom,
regardless of the number of distinct positions at that mass. -/
theorem wordOrbitDriftError_moments_of_atom (n p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) {B : ℝ}
    (hAtom : let N := population n
             let A := fun ω => Real.sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω
             MemLp A p (runLaw M.toSamplerData n) ∧ lpNorm A p (runLaw M.toSamplerData n) ≤ B) :
    MemLp (S.wordOrbitDriftError n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (S.wordOrbitDriftError n H) p (runLaw M.toSamplerData n) ≤ H * (B + 3/Real.sqrt 2) := by
  let N := population n
  let μ := runLaw M.toSamplerData n
  let A := fun ω => Real.sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω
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
theorem wordOrbitDriftError_moments_bins {H : ℝ} (E : S.Envelope H)
    (n p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) :
    MemLp (S.wordOrbitDriftError n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (S.wordOrbitDriftError n H) p (runLaw M.toSamplerData n) ≤
      H * (E.binMomentBound p + 3/Real.sqrt 2) :=
  S.wordOrbitDriftError_moments_of_atom n p hp hH
    ⟨(S.lpNorm_scaled_historicalAtomMaximum_le_bins E n p hp hH).1,
      S.lpNorm_scaled_historicalAtomMaximum_uniform_bins E n p hp hH⟩

variable {F : Fin m → Point d → ℝ} [NeZero m]

theorem intervalIntegrable_wordOrbitRecord (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (k n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (S.wordOrbitRecord W F k n ω) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  apply IntegrableOn.mono_set (t := Icc 0 t) _ Ioc_subset_Icc_self
  apply Integrable.of_bound (C := 2*Real.sqrt (population n)*(1+t))
  · apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    exact (S.lowerSemicontinuous_wordOrbitRecord W hF hB k n ω ht).measurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    obtain ⟨h₀,h₁⟩ := S.wordOrbitRecord_bounds W hF hB k n ω hs
    exact (abs_of_nonneg h₀).trans_le h₁

omit [NeZero m] in
/-- Actual G3.39 integrand bound. The adaptive inflow prepends one letter to the
same leaf and the cutoff error prepends a cut to the constant-one leaf. -/
theorem abs_recordPredictiveDrift_wordOrbit_le {H : ℝ} (hsel : S.Selects W H) (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1)
    {k n : ℕ} (z : WalkOrbitIndex P m k) (ω : Noise M.toSamplerData n) {t : ℝ}
    (ht : t ∈ Icc 0 H) :
    |S.recordPredictiveDrift H n ω t (W.wordOrbitTest F z)| ≤
      wordOrbitDriftCoefficient H * S.wordOrbitRecord W F (k+1) n ω t +
      (Real.sqrt (population n) * S.historicalAtomMaximum n ⌈population n*H⌉₊ ω + 3 / Real.sqrt (population n)) := by
  let R := S.wordOrbitRecord W F (k+1) n ω t
  let j := completed n t
  let q := S.currentMass n ω j
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hj : j ≤ ⌈N*H⌉₊ := (Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left ht.2 hN.le))
  have hq : q ∈ Icc 0 1 := S.currentMass_bounds n ω j
  have hj' : j ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 hN.le)
  let Q := S.select n j (S.live n ω j) (ω.2 j).1
  obtain ⟨p,hp⟩ := hsel hj' (S.live n ω j) (ω.2 j).1
  have hrev : Q.Reversible := by unfold Q; rw [hp]; exact W.reversible p
  let w : WalkOrbitIndex P m (k+1) :=
    ⟨z.1, (p,WordOp.inflow ⟨q,hq⟩) :: z.2.val, Nat.succ_le_succ z.2.2⟩
  have hInfl : |S.centeredRecord n ω t (cutTest M q (refreshProduct M Q.moves q (W.wordOrbitTest F z)))| ≤ R := by
    unfold Q
    rw [hp]
    exact S.le_wordOrbitRecord W hF hB ω ht.1 w
  have hCut : S.strictCutError n ω t ≤ R := by
    apply ciSup_le
    intro a
    let v : WalkOrbitIndex P m (k+1) := ⟨i₁,[(p,.cut a)],Nat.succ_le_succ (Nat.zero_le _)⟩
    simpa only [v, WalkFamily.wordOrbitTest,WalkFamily.wordTest,refreshWordTest,h₁] using S.le_wordOrbitRecord W hF hB ω ht.1 v
  have hR : 0 ≤ R := (abs_nonneg _).trans hInfl
  have ha := S.recordMean_le_historicalAtomMaximum n _ ω hj q
  have hfrac : N*t-j ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le
  obtain ⟨hm,hb⟩ := W.wordOrbitTest_properties hF hB z
  have h := S.abs_recordPredictiveDrift_le n ω ht hrev hm hb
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
theorem wordOrbitRecord_drift_recursion {H : ℝ} (hsel : S.Selects W H)
    (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1) (k n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    S.wordOrbitRecord W F k n ω t ≤ (S.wordOrbitSource W F k n H ω + S.wordOrbitDriftError n H ω) +
      wordOrbitDriftCoefficient H * ∫ s in 0..t, S.wordOrbitRecord W F (k+1) n ω s := by
  let E := Real.sqrt (population n)*S.historicalAtomMaximum n ⌈population n*H⌉₊ ω + 3/Real.sqrt (population n)
  let b := wordOrbitDriftCoefficient H
  let R := S.wordOrbitRecord W F (k+1) n ω
  have hE : 0 ≤ E := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (S.historicalAtomMaximum_nonneg ..)) (by positivity)
  have hI : IntervalIntegrable R volume 0 t := S.intervalIntegrable_wordOrbitRecord W hF hB _ _ ω ht.1
  apply ciSup_le
  intro z
  let f := W.wordOrbitTest F z
  obtain ⟨hm,hb⟩ := W.wordOrbitTest_properties hF hB z
  let D := fun s => S.recordPredictiveDrift H n ω s f
  have hrec : S.centeredRecord n ω t f = S.interpolatedSource n f ω t + ∫ s in 0..t, D s :=
    S.centeredRecord_eq_initial_add_noise_add_drift ht n ω hm hb
  have hsource := (S.le_source_sup_unit n ω ht hb).trans (S.le_wordOrbitSource W hF hB ω (ht.1.trans ht.2) z)
  have hD : IntervalIntegrable D volume 0 t := S.intervalIntegrable_recordPredictiveDrift n ω ht hm hb
  have hd : |∫ s in 0..t, D s| ≤ b*(∫ s in 0..t, R s) + H*E := by
    apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    apply (intervalIntegral.integral_mono_on ht.1 hD.abs ((hI.const_mul b).add intervalIntegrable_const)
      (fun s hs => S.abs_recordPredictiveDrift_wordOrbit_le W hsel hF hB i₁ h₁ z ω ⟨hs.1,hs.2.trans ht.2⟩)).trans
    rw [intervalIntegral.integral_add (hI.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right ht.2 hE) _
  change |S.centeredRecord n ω t f| ≤ _
  rw [hrec]
  exact (abs_add_le ..).trans ((add_le_add hsource hd).trans_eq (by change _ = (_ + H*E) + b*(∫ s in 0..t, R s); ring))

end ParticleReview.AdaptiveRule
