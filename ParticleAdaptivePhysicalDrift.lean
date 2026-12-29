module

public import ParticleAdaptiveRecursion
public import RefreshFluidCutoff

/-! # Physical live and predictive drift for adaptive schedules (G3.34–35)

The boundary term counts the entire shell. Reversibility enters through
the strict-cut integral identity at the realised cutoff for the
schedule chosen from the live cloud and fresh order. The comparison
requires reversibility only for the particular schedule being evaluated. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- The conditional prediction at event k+1 counts all labels outside
the victim slot, using this event's single frozen schedule. -/
theorem survivorRefreshMean_eq_liveMean_sub_deleted (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (f : Point d → ℝ) :
    let z := S.deleted n ω (k+1)
    let g := refreshProduct M (S.select n k (S.live n ω k) (ω.2 k).1).moves (S.currentMass n ω k) f
    S.predict n k f ω =
      (population n * S.liveMean n ω k g - g z) / (n+1:ℝ) := by
  rw [← S.mass_deleted_succ n ω k]
  let X := S.live n ω k
  let i := victim M.toSamplerData X (ω.2 k).1
  let g := refreshProduct M (S.select n k (S.live n ω k) (ω.2 k).1).moves (M.mass (X i)) f
  change (∑ a, g (X (i.succAbove a))) / (n + 1 : ℝ) =
    ((n + 2 : ℝ) * ((∑ j, g (X j)) / (n + 2 : ℝ)) - g (X i)) / (n + 1 : ℝ)
  rw [mul_div_cancel₀ _ (by positivity), Fin.sum_univ_succAbove (fun j => g (X j)) i, add_sub_cancel_left]

/-- G3.35 on every noise stream. Only the Markov bound is needed here. -/
theorem abs_survivorRefreshMean_sub_liveProduct (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |S.predict n k f ω -
      S.liveMean n ω k (refreshProduct M (S.select n k (S.live n ω k) (ω.2 k).1).moves (S.currentMass n ω k) f)| ≤
      2*C/population n := by
  let z := S.deleted n ω (k+1)
  let g := refreshProduct M (S.select n k (S.live n ω k) (ω.2 k).1).moves (S.currentMass n ω k) f
  let P := S.predict n k f ω
  let L := S.liveMean n ω k g
  have hsum : P = (population n * L - g z)/(n+1:ℝ) :=
    S.survivorRefreshMean_eq_liveMean_sub_deleted n ω k f
  have he : (P-L)*population n = P-g z := by
    have h := (eq_div_iff (by positivity : (n+1:ℝ) ≠ 0)).mp hsum
    dsimp only [population] at h ⊢
    linarith only [h]
  change |P-L| ≤ _
  have hN : 0 < population n := by unfold population; positivity
  rw [le_div_iff₀ hN, ← abs_of_pos hN, ← abs_mul, he]
  have hP : |P| ≤ C := S.abs_predict_le n k hb ω
  have hg : |g z| ≤ C :=
    abs_refreshProduct_le M _ (S.select n k (S.live n ω k) (ω.2 k).1).markov_moves _ hb z
  exact (abs_sub _ _).trans (by change |P|+|g z| ≤ _; linarith only [hP,hg])

theorem abs_live_boundary_le_record_atom (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) (a : ℝ) {f : Point d → ℝ} {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    |S.liveMean n ω k (fun x => if M.mass x = a then f x else 0)| ≤
      S.recordMean n ω k ({x | M.mass x = a}.indicator (1 : Point d → ℝ)) * C := by
  let g := {x | M.mass x = a}.indicator (1 : Point d → ℝ)
  have hC := (abs_nonneg _).trans (hb 0)
  have hg : 0 ≤ g := Set.indicator_nonneg fun _ _ => zero_le_one
  have hmass : S.liveMean n ω k g ≤ S.recordMean n ω k g := by
    rw [recordMean_eq_liveMean_add_deleted]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun i _ => hg _) (by unfold population; positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right hmass hC)
  unfold liveMean
  rw [abs_div, abs_of_pos (by positivity : 0 < (n+2:ℝ)), div_mul_eq_mul_div, Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum _)
  intro i _
  change |if M.mass (S.live n ω k i) = a then _ else 0| ≤ g (S.live n ω k i) * C
  by_cases he : M.mass (S.live n ω k i) = a <;> simp [g, he, hb]

/-- G3.34 at the actual observation time. At a completed event the last term is
zero. Inside a cell it accounts for precisely the fraction of the next birth
in the historical record. The atom bound counts all historical labels at q. -/
theorem scaled_live_drift_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t)
    (hrev : (S.select n (completed n t) (S.live n ω (completed n t)) (ω.2 (completed n t)).1).Reversible)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    let N := population n
    let k := completed n t
    let q := S.currentMass n ω k
    let P := refreshProduct M (S.select n k (S.live n ω k) (ω.2 k).1).moves q f
    Real.sqrt N * |S.liveMean n ω k P - fluidLiveMean M t f| ≤
      |S.centeredRecord n ω t (cutTest M q P)| +
      (2 * Real.exp t * C) * S.strictCutError n ω t +
      Real.sqrt N * S.recordMean n ω k ({x | M.mass x = q}.indicator (1 : Point d → ℝ)) * C +
      (N*t-k) * C / Real.sqrt N := by
  intro N k q P
  let g := cutTest M q P
  let θ := N*t-k
  let L := S.liveMean n ω k P
  let A := S.recordAt n ω t g
  let R := S.recordMean n ω k g
  let Z := fluidRecordMean M t g
  let b := S.liveMean n ω k (fun x => if M.mass x = q then P x else 0)
  let α := S.recordMean n ω k ({x | M.mass x = q}.indicator (1 : Point d → ℝ))
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hC := (abs_nonneg _).trans (hb 0)
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have bP : ∀ x, |P x| ≤ C :=
    abs_refreshProduct_le M _ (S.select n k (S.live n ω k) (ω.2 k).1).markov_moves q hb
  have bg (x) : |g x| ≤ C := by by_cases hz : M.mass x < q <;> simp [g,cutTest,hz,bP,hC]
  have he : L = R+b := S.liveMean_eq_recordMean_cut_add_boundary n ω k P
  have hbd : |b| ≤ α*C := S.abs_live_boundary_le_record_atom n ω k q bP
  have hfrac : |R-A| ≤ θ*C/N := by
    have hA : A = R + θ*g (S.birth n ω (k+1))/N := by
      change (if θ = 0 then R else _) = _
      split_ifs with h
      · simp [h]
      · rfl
    rw [hA, show R - (R + θ*g (S.birth n ω (k+1))/N) =
      -(θ*g (S.birth n ω (k+1))/N) by ring,
      abs_neg, abs_div, abs_of_pos hN, abs_mul, abs_of_nonneg hθ]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bg _) hθ) hN.le
  have hτ : |Z - fluidLiveMean M t f| ≤ 2*Real.exp t*C*|q-r t| :=
    (S.select n k (S.live n ω k) (ω.2 k).1).abs_fluidRecordMean_inflow_sub_live_le
      hrev ht (S.currentMass_bounds n ω k) hf hb
  have hq := S.scaled_currentMass_sub_r_le_strictCutError n ω ht
  have hscaled := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*Real.exp t*C)
  have hfrac' : Real.sqrt N * (θ*C/N) = θ*C/Real.sqrt N := by
    field_simp [hN.ne',hroot.ne']
    rw [Real.sq_sqrt hN.le]
    ring
  have hXi : |S.centeredRecord n ω t g| = Real.sqrt N * |A-Z| := by
    rw [centeredRecord, abs_mul, abs_of_nonneg hroot.le]
  have htot : |L - fluidLiveMean M t f| ≤
      |A-Z| + 2*Real.exp t*C*|q-r t| + α*C + θ*C/N := by
    rw [show L-fluidLiveMean M t f = ((A-Z)+(Z-fluidLiveMean M t f)+b)+(R-A) by rw [he]; ring]
    exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add ((abs_add_le ..).trans (add_le_add le_rfl hτ)) hbd)) hfrac)
  change Real.sqrt N * |L - _| ≤ |S.centeredRecord n ω t g| + _ + Real.sqrt N * α * C + θ*C/Real.sqrt N
  rw [hXi, ← hfrac']
  apply (mul_le_mul_of_nonneg_left htot hroot.le).trans
  change 2*Real.exp t*C*(Real.sqrt N * |q-r t|) ≤ _ at hscaled
  linarith only [hscaled]

/-- G3.34 at grid time k/N. The cutoff atom of the completed record is a
pathwise upper bound on the mass of the tied live labels. -/
theorem scaled_live_grid_drift_le (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (hrev : (S.select n k (S.live n ω k) (ω.2 k).1).Reversible)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let N := population n
    let t := (k:ℝ)/N
    let q := S.currentMass n ω k
    let P := refreshProduct M (S.select n k (S.live n ω k) (ω.2 k).1).moves q f
    Real.sqrt N * |S.liveMean n ω k P - fluidLiveMean M t f| ≤
      |S.centeredRecord n ω t (cutTest M q P)| + (2*Real.exp t*C)*S.strictCutError n ω t +
      Real.sqrt N * S.recordMean n ω k ({x | M.mass x = q}.indicator (1 : Point d → ℝ))*C := by
  intro N t q P
  have hN : 0 < N := by dsimp [N,population]; positivity
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hN.le
  have he : population n * t = k := by change N * ((k:ℝ)/N) = k; field_simp [hN.ne']
  have hk : completed n t = k := by simp [completed,he]
  simpa only [hk, he, sub_self, zero_mul, zero_div, add_zero] using
    S.scaled_live_drift_le n ω ht (by rw [hk]; exact hrev) hf hb

/-- G3.34–35 for the centred conditional drift in G2T.60 at every observation
time. The survivor correction contributes 2C/√N, and an interpolated birth
contributes θC/√N. This includes the prescribed zero drift at a final grid point. -/
theorem abs_recordPredictiveDrift_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H)
    (hrev : (S.select n (completed n t) (S.live n ω (completed n t)) (ω.2 (completed n t)).1).Reversible)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    let N := population n
    let k := completed n t
    let q := S.currentMass n ω k
    let P := refreshProduct M (S.select n k (S.live n ω k) (ω.2 k).1).moves q f
    |S.recordPredictiveDrift H n ω t f| ≤
      |S.centeredRecord n ω t (cutTest M q P)| +
      (2 * Real.exp t * C) * S.strictCutError n ω t +
      Real.sqrt N * S.recordMean n ω k ({x | M.mass x = q}.indicator (1 : Point d → ℝ)) * C +
      (2 + (N*t-k)) * C / Real.sqrt N := by
  intro N k q P
  let A := S.predict n k f ω
  let L := S.liveMean n ω k P
  let θ := N*t-k
  let Z := |S.centeredRecord n ω t (cutTest M q P)| + (2*Real.exp t*C)*S.strictCutError n ω t +
    Real.sqrt N * S.recordMean n ω k ({x | M.mass x = q}.indicator (1 : Point d → ℝ))*C
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hC := (abs_nonneg _).trans (hb 0)
  have hl : Real.sqrt N * |L-fluidLiveMean M t f| ≤ Z+θ*C/Real.sqrt N :=
    S.scaled_live_drift_le n ω ht.1 hrev hf hb
  have hs : |A-L| ≤ 2*C/N := S.abs_survivorRefreshMean_sub_liveProduct n ω k hb
  have h₀ : Real.sqrt N*(2*C/N) = 2*C/Real.sqrt N := by
    field_simp [hN.ne',hroot.ne']
    rw [Real.sq_sqrt hN.le]
    ring
  change |recordPredictiveDrift ..| ≤ Z+(2+θ)*C/Real.sqrt N
  have rhs : Z+(2+θ)*C/Real.sqrt N = Z+θ*C/Real.sqrt N + 2*C/Real.sqrt N := by ring
  rw [rhs, recordPredictiveDrift]
  split_ifs
  · rw [abs_zero]
    exact add_nonneg ((mul_nonneg hroot.le (abs_nonneg _)).trans hl) (by positivity)
  · change |Real.sqrt N*(A-fluidLiveMean M t f)| ≤ _
    rw [abs_mul, abs_of_pos hroot]
    apply (mul_le_mul_of_nonneg_left (abs_sub_le A L _) hroot.le).trans
    rw [mul_add, add_comm, ← h₀]
    exact add_le_add hl (mul_le_mul_of_nonneg_left hs hroot.le)

end ParticleReview.AdaptiveRule
