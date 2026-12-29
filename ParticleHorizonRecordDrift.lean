module

public import ParticleHorizonRecordRank
public import RefreshOrbitMoment
import ParticleHitCenter

/-! # A constant coefficient for the record recursion

On the doubled mass interval use the physical drift comparison with
relative displacement. Beyond it the envelope controls both means.
In either case the coefficient of the next depth is five, independently
of the horizon. The boundary error still counts the whole tied shell. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Compare the actual survivor prediction with the strict interpolated
inflow. There is one removed slot, one boundary shell and a partial birth. -/
private theorem prediction_record_gap (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ}
    (ht : 0 ≤ t) {f : Point d → ℝ} (hb : ∀ x, |f x| ≤ 1) :
    let k := completed n t
    let q := S.currentMass n ω k
    let P := refreshProduct M S.moves q f
    let A := survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f
    |A - S.recordAt n ω t (cutTest M q P)| ≤
      S.recordMean n ω k ({x | M.mass x = q}.indicator (1 : Point d → ℝ)) +
        3 / population n := by
  intro k q P A
  let L := S.liveMean n ω k P
  let g := cutTest M q P
  let R := S.recordMean n ω k g
  let N := population n
  let θ := N*t-k
  have hN : 0 < N := by unfold N population; positivity
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have hθ' : θ ≤ 1 := (Nat.self_sub_floor_lt_one _).le
  have bP : ∀ x, |P x| ≤ 1 := abs_refreshProduct_le M S.moves S.markov_moves q hb
  have hAL : |A-L| ≤ 2 / N := by simpa using S.abs_survivorRefreshMean_sub_liveProduct n ω k hb
  have hLR : |L-R| ≤ S.recordMean n ω k ({x | M.mass x = q}.indicator (1 : Point d → ℝ)) := by
    have h := S.abs_live_boundary_le_record_atom n ω k q bP
    rw [mul_one] at h
    unfold L
    rw [S.liveMean_eq_recordMean_cut_add_boundary n ω k P, add_sub_cancel_left]
    exact h
  have hR : |R - S.recordAt n ω t g| ≤ 1 / N := by
    have he : S.recordAt n ω t g = R + θ*g (S.birth n ω (k+1))/N := by
      change (if θ = 0 then R else _) = _
      split_ifs with h
      · simp [h]
      · rfl
    have bg (x) : |g x| ≤ 1 := by unfold g cutTest; split <;> simp [bP]
    rw [he, sub_add_cancel_left, abs_neg, abs_div, abs_of_pos hN, abs_mul, abs_of_nonneg hθ]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right hθ (bg _)).trans hθ') hN.le
  exact (abs_sub_le A L _).trans ((add_le_add hAL ((abs_sub_le L R _).trans
    (add_le_add hLR hR))).trans_eq (by unfold N; ring))

/-- Same-time predictive drift, with the same coefficient at every time. -/
theorem horizon_drift (hrev : S.Reversible) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) :
    let k := completed n t
    let q := S.currentMass n ω k
    |S.recordPredictiveDrift H n ω t f| ≤
      |S.centeredRecord n ω t (cutTest M q (refreshProduct M S.moves q f))| +
      4 * S.strictCutError n ω t +
      (sqrt (population n) * S.historicalAtomMaximum n ⌈population n*H⌉₊ ω +
        3 / sqrt (population n)) := by
  intro k q
  let N := population n
  let g := cutTest M q (refreshProduct M S.moves q f)
  let A := survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f
  let L := fluidLiveMean M t f
  let R := S.recordAt n ω t g
  let Z := fluidRecordMean M t g
  let B := S.historicalAtomMaximum n ⌈N*H⌉₊ ω
  have hN : 0 < N := by unfold N population; positivity
  have hU := sqrt_pos.mpr hN
  have hB : 0 ≤ B := S.historicalAtomMaximum_nonneg ..
  have hclip := clipped_relative_cutoff S n ω ht.1
  have hD : 0 ≤ S.strictCutError n ω t := by
    have hzero : 0 ≤ sqrt N * min (exp t * |q-r t|) 1 := by positivity
    exact nonneg_of_mul_nonneg_right (hzero.trans hclip) (by norm_num)
  have hL : |L| ≤ 1 := abs_fluidLiveMean M ht.1 hb
  have hA : |A| ≤ 1 := S.abs_survivorRefreshMean_le _ _ hb
  change |S.recordPredictiveDrift H n ω t f| ≤
    |S.centeredRecord n ω t g| + 4 * S.strictCutError n ω t + (sqrt N*B + 3/sqrt N)
  rw [RefreshSchedule.recordPredictiveDrift]
  split_ifs
  · rw [abs_zero]; positivity
  change |sqrt N * (A-L)| ≤ _
  rw [abs_mul, abs_of_pos hU]
  rcases le_total (exp t * |q-r t|) 1 with h | h
  · rw [min_eq_left h] at hclip
    have hk : k ≤ ⌈N*H⌉₊ :=
      (Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left ht.2 hN.le))
    have hAR : |A-R| ≤ B + 3/N := (prediction_record_gap S n ω ht.1 hb).trans
      (add_le_add (S.recordMean_le_historicalAtomMaximum n _ ω hk q) le_rfl)
    have hZ : |Z-L| ≤ 2 * exp t * 1 * |q-r t| :=
      S.abs_fluidRecordMean_inflow_sub_live_le hrev ht.1 (S.currentMass_bounds n ω k) hf hb
    have hsmall : sqrt N * (3/N) = 3/sqrt N := by
      field_simp
      rw [sq_sqrt hN.le]
    have hXi : |S.centeredRecord n ω t g| = sqrt N * |R-Z| := by
      rw [RefreshSchedule.centeredRecord, abs_mul, abs_of_pos hU]
    rw [hXi]
    apply (mul_le_mul_of_nonneg_left ((abs_sub_le A R L).trans
      (add_le_add hAR ((abs_sub_le R Z L).trans (add_le_add le_rfl hZ)))) hU.le).trans
    change sqrt N * (exp t * |q-r t|) ≤ _ at hclip
    linarith only [hclip,hsmall]
  · rw [min_eq_right h, mul_one] at hclip
    have hAL := mul_le_mul_of_nonneg_left ((abs_sub A L).trans (add_le_add hA hL)) hU.le
    have hlarge : sqrt N * |A-L| ≤ 4 * S.strictCutError n ω t := by
      change sqrt N ≤ _ at hclip
      linarith only [hAL,hclip]
    exact hlarge.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity)))

variable {F : Fin m → Point d → ℝ}

/-- Actual G3.39 integrand bound. The adaptive inflow prepends one letter to the
same leaf and the cutoff error prepends a cut to the constant-one leaf. -/
theorem horizon_word_drift (hrev : S.Reversible) (hF : ∀ i, Measurable (F i))
    (hB : ∀ i x, |F i x| ≤ 1) (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1)
    {k n : ℕ} (z : WordOrbitIndex m k) (ω : Noise M.toSamplerData n) {t H : ℝ}
    (ht : t ∈ Icc 0 H) :
    |S.recordPredictiveDrift H n ω t (S.wordOrbitTest F z)| ≤
      5 * S.wordOrbitRecord F (k+1) n ω t +
      (Real.sqrt (population n) * S.historicalAtomMaximum n ⌈population n*H⌉₊ ω + 3 / Real.sqrt (population n)) := by
  let R := S.wordOrbitRecord F (k+1) n ω t
  let j := completed n t
  let q := S.currentMass n ω j
  have hq : q ∈ Icc 0 1 := S.currentMass_bounds n ω j
  let w : WordOrbitIndex m (k+1) := ⟨z.1, WordOp.inflow ⟨q,hq⟩ :: z.2.val, Nat.succ_le_succ z.2.2⟩
  have hInfl : |S.centeredRecord n ω t (cutTest M q (refreshProduct M S.moves q (S.wordOrbitTest F z)))| ≤ R :=
    S.le_wordOrbitRecord hF hB ω ht.1 w
  have hCut : S.strictCutError n ω t ≤ R := by
    apply ciSup_le
    intro a
    let v : WordOrbitIndex m (k+1) := ⟨i₁,[.cut a],Nat.succ_le_succ (Nat.zero_le _)⟩
    simpa only [v, RefreshSchedule.wordOrbitTest,refreshWordTest,h₁] using S.le_wordOrbitRecord hF hB ω ht.1 v
  obtain ⟨hm,hb⟩ := S.wordOrbitTest_properties hF hB z
  apply (horizon_drift S hrev n ω ht hm hb).trans
  exact add_le_add ((add_le_add hInfl (mul_le_mul_of_nonneg_left hCut (by norm_num))).trans_eq
    (by change R + 4*R = 5*R; ring)) le_rfl

/-- The physical depth recursion on each actual run, simultaneously in depth and
time. The bound includes the historical atom through the ceiling event. -/
theorem horizon_recursion [NeZero m] (hrev : S.Reversible)
    (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1) (k n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) :
    S.wordOrbitRecord F k n ω t ≤ (S.wordOrbitSource F k n H ω + S.wordOrbitDriftError n H ω) +
      5 * ∫ s in 0..t, S.wordOrbitRecord F (k+1) n ω s := by
  let E := Real.sqrt (population n)*S.historicalAtomMaximum n ⌈population n*H⌉₊ ω + 3/Real.sqrt (population n)
  let b : ℝ := 5
  let R := S.wordOrbitRecord F (k+1) n ω
  have hE : 0 ≤ E := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (S.historicalAtomMaximum_nonneg ..)) (by positivity)
  have hI : IntervalIntegrable R volume 0 t := S.intervalIntegrable_wordOrbitRecord hF hB _ _ ω ht.1
  apply ciSup_le
  intro z
  let f := S.wordOrbitTest F z
  obtain ⟨hm,hb⟩ := S.wordOrbitTest_properties hF hB z
  let D := fun s => S.recordPredictiveDrift H n ω s f
  have hrec : S.centeredRecord n ω t f = S.interpolatedSource n f ω t + ∫ s in 0..t, D s :=
    S.centeredRecord_eq_initial_add_noise_add_drift ht n ω hm hb
  have hsource := (S.le_source_sup_unit n ω ht hb).trans (S.le_wordOrbitSource hF hB ω (ht.1.trans ht.2) z)
  have hD : IntervalIntegrable D volume 0 t := S.intervalIntegrable_recordPredictiveDrift n ω ht hm hb
  have hd : |∫ s in 0..t, D s| ≤ b*(∫ s in 0..t, R s) + H*E := by
    apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    apply (intervalIntegral.integral_mono_on ht.1 hD.abs ((hI.const_mul b).add intervalIntegrable_const)
      (fun s hs => horizon_word_drift S hrev hF hB i₁ h₁ z ω ⟨hs.1,hs.2.trans ht.2⟩)).trans
    rw [intervalIntegral.integral_add (hI.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right ht.2 hE) _
  change |S.centeredRecord n ω t f| ≤ _
  rw [hrec]
  exact (abs_add_le ..).trans ((add_le_add hsource hd).trans_eq (by change _ = (_ + H*E) + b*(∫ s in 0..t, R s); ring))

end ParticleReview.Shrinking
