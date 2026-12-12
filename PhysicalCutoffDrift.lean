module

public import FluidCutoffPerturbation
public import CenteredRecordRecursion
public import QuantileStability
public import FluidWeakEquation

/-! # The physical rank and inflow drift bounds on the actual row (G3.31–35) -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace NestedSampling
variable {d : ℕ}

/-- Scaled strict-cut error at observation time t. The supremum is over the
deterministic compact mass-parameter interval. -/
def strictCutError (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  ⨆ a : Icc (0:ℝ) 1, |centeredRecord M n ω t (cutTest M a (fun _ => 1))|

theorem currentMass_bounds (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    currentMass M n ω k ∈ Icc 0 1 := by
  have he : M.mass (deleted M.toSamplerData n ω (k+1)) = currentMass M n ω k :=
    ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt n ω k
  rw [← he]
  exact ⟨ENNReal.toReal_nonneg, (M.mass_lt_one _).le⟩

/-- G3.31 with the strict mass cuts and the actual interpolated record. Testing
at levels strictly between the two quantiles handles both one-sided limits. -/
theorem scaled_currentMass_sub_r_le_strictCutError (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (population n) * |currentMass M n ω (completed n t) - r t| ≤ strictCutError M n ω t := by
  let N := population n
  let a₀ := r t
  let q := currentMass M n ω (completed n t)
  let ρ := recordMeasureAt M n ω t
  let ν := fluidRecordLaw M t
  let S (a : ℝ) := {x | M.mass x < a}
  let F (a : ℝ) := ν.real (S a)
  let G (a : ℝ) : ℝ := ρ (S a)
  let D := strictCutError M n ω t
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hs := Real.sqrt_pos.mpr hN
  have hq : q ∈ Icc 0 1 := currentMass_bounds M n ω _
  have ha₀ : a₀ ∈ Icc 0 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  have hcut (a : ℝ) : (S a).indicator (1 : Point d → ℝ) = cutTest M a (fun _ => 1) := rfl
  have hMeas (a : ℝ) : Measurable (cutTest M a (fun _ => 1)) :=
    measurable_one.indicator (measurableSet_lt M.measurable_mass measurable_const)
  have hb' (a : ℝ) (x) : |cutTest M a (fun _ => 1) x| ≤ 1 := by dsimp [cutTest]; split <;> norm_num
  have hsup (a : Icc (0:ℝ) 1) : |centeredRecord M n ω t (cutTest M a (fun _ => 1))| ≤ D := by
    apply le_ciSup (f := fun a : Icc (0:ℝ) 1 => |centeredRecord M n ω t (cutTest M a (fun _ => 1))|)
    exact ⟨_, forall_mem_range.mpr fun u => abs_centeredRecord_le M n ω ht (hMeas u) (hb' u)⟩
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hsup ⟨q,hq⟩)
  have hF (a : ℝ) : F a = fluidRecordMean M t (cutTest M a (fun _ => 1)) := by
    rw [← integral_fluidRecordLaw, ← hcut, integral_indicator_one (measurableSet_lt M.measurable_mass measurable_const)]
  have hG (a : ℝ) : G a = recordAt M n ω t (cutTest M a (fun _ => 1)) :=
    recordMeasureAt_apply M n ω ht _
  have herr (a : ℝ) (ha : a ∈ Icc 0 1) : |G a - F a| ≤ D / Real.sqrt N := by
    rw [le_div_iff₀ hs, hG, hF, mul_comm, ← abs_of_nonneg hs.le, ← abs_mul]
    exact hsup ⟨a,ha⟩
  have hdiff (a : ℝ) : F a = ν.real {x | M.mass x ≤ a} := by
    apply strict_massCDF_eq_closed_of_null
    let := nullSingleton_fluidRecordLaw_mass M t
    change ν (M.mass ⁻¹' {a}) = 0
    rw [← Measure.map_apply M.measurable_mass (measurableSet_singleton a)]
    exact measure_singleton a
  have hinc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : b-a ≤ F b-F a := by
    rw [hdiff, hdiff]
    exact sub_le_massCDF_sub M (prior_le_fluidRecordLaw M ht) ha hab hb
  have hunit : F a₀ = 1 := (borelInflow_fluidRecordLaw M t).2 t ⟨ht,le_rfl⟩
  have hrank (a : ℝ) : 1 ≤ (ρ {x | M.mass x ≤ a} : ℝ) ↔ q ≤ a := by
    rw [recordMeasureAt_apply M n ω ht]
    exact one_le_recordAt_closedCut_iff M n ω ht a
  have hupp {a : ℝ} (ha : a < q) : G a < 1 := by
    apply lt_of_le_of_lt _ (lt_of_not_ge (fun h => ha.not_ge ((hrank a).mp h)))
    exact_mod_cast ρ.apply_mono (fun x (hx : M.mass x < a) => hx.le)
  have hlow {a : ℝ} (ha : q < a) : 1 ≤ G a := by
    apply ((hrank q).mpr le_rfl).trans
    exact_mod_cast ρ.apply_mono (fun x (hx : M.mass x ≤ q) => hx.trans_lt ha)
  change Real.sqrt N * |q - a₀| ≤ D
  rw [mul_comm, ← le_div_iff₀ hs, abs_le]
  have he : 0 ≤ D / Real.sqrt N := div_nonneg hD0 hs.le
  constructor
  · by_contra! h
    obtain ⟨a,hqa,ha⟩ := exists_between (show q < a₀-D/Real.sqrt N by linarith)
    have ha' : a ∈ Icc 0 1 := ⟨hq.1.trans hqa.le, (by linarith [ha₀.2] : a ≤ 1)⟩
    have := hinc ha'.1 (by linarith : a ≤ a₀) ha₀.2
    linarith [(abs_le.mp (herr a ha')).2, hlow hqa]
  · by_contra! h
    obtain ⟨a,ha,haq⟩ := exists_between (show a₀+D/Real.sqrt N < q by linarith)
    have ha' : a ∈ Icc 0 1 := ⟨by linarith [ha₀.1], haq.le.trans hq.2⟩
    have := hinc ha₀.1 (by linarith : a₀ ≤ a) ha'.2
    linarith [(abs_le.mp (herr a ha')).1, hupp haq]

theorem abs_live_boundary_le_record_atom (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) (a : ℝ) {f : Point d → ℝ} {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    |liveMean M.toSamplerData n ω k (fun x => if M.mass x = a then f x else 0)| ≤
      recordMean M n ω k ({x | M.mass x = a}.indicator (1 : Point d → ℝ)) * C := by
  let D := M.toSamplerData
  let g := {x | M.mass x = a}.indicator (1 : Point d → ℝ)
  have hC := (abs_nonneg _).trans (hb 0)
  have hg : 0 ≤ g := Set.indicator_nonneg fun _ _ => zero_le_one
  have hmass : liveMean D n ω k g ≤ recordMean M n ω k g := by
    rw [recordMean_eq_liveMean_add_deleted]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun i _ => hg _) (by unfold population; positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right hmass hC)
  unfold liveMean
  rw [abs_div, abs_of_pos (by positivity : 0 < (n+2:ℝ)), div_mul_eq_mul_div, Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum _)
  intro i _
  change |if M.mass (live D n ω k i) = a then _ else 0| ≤ g (live D n ω k i) * C
  by_cases he : M.mass (live D n ω k i) = a <;> simp [g, he, hb]

/-- G3.34 at the actual observation time. At a completed event the last term is
zero. Inside a cell it accounts for precisely the fraction of the next birth
in the historical record. The atom bound counts all historical labels at q. -/
theorem scaled_live_drift_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    let N := population n
    let k := completed n t
    let q := currentMass M n ω k
    let P := replacementTest M q f
    Real.sqrt N * |liveMean M.toSamplerData n ω k P - fluidLiveMean M t f| ≤
      |centeredRecord M n ω t (cutTest M q P)| +
      (2 * Real.exp t * C) * strictCutError M n ω t +
      Real.sqrt N * recordMean M n ω k ({x | M.mass x = q}.indicator (1 : Point d → ℝ)) * C +
      (N*t-k) * C / Real.sqrt N := by
  intro N k q P
  let g := cutTest M q P
  let θ := N*t-k
  let L := liveMean M.toSamplerData n ω k P
  let A := recordAt M n ω t g
  let R := recordMean M n ω k g
  let Z := fluidRecordMean M t g
  let b := liveMean M.toSamplerData n ω k (fun x => if M.mass x = q then P x else 0)
  let α := recordMean M n ω k ({x | M.mass x = q}.indicator (1 : Point d → ℝ))
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hC := (abs_nonneg _).trans (hb 0)
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have bP : ∀ x, |P x| ≤ C := abs_iterate_attemptTest_le M q M.T hb
  have bg (x) : |g x| ≤ C := by by_cases hz : M.mass x < q <;> simp [g,cutTest,hz,bP,hC]
  have he : L = R+b := liveMean_eq_recordMean_cut_add_boundary M n ω k P
  have hbd : |b| ≤ α*C := abs_live_boundary_le_record_atom M n ω k q bP
  have hfrac : |R-A| ≤ θ*C/N := by
    have hA : A = R + θ*g (birth M.toSamplerData n ω (k+1))/N := by
      change (if θ = 0 then R else _) = _
      split_ifs with h
      · simp [h]
      · rfl
    rw [hA, show R - (R + θ*g (birth M.toSamplerData n ω (k+1))/N) =
      -(θ*g (birth M.toSamplerData n ω (k+1))/N) by ring,
      abs_neg, abs_div, abs_of_pos hN, abs_mul, abs_of_nonneg hθ]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bg _) hθ) hN.le
  have hτ : |Z - fluidLiveMean M t f| ≤ 2*Real.exp t*C*|q-r t| :=
    abs_fluidRecordMean_inflow_sub_live_le M ht (currentMass_bounds M n ω k) hf hb
  have hq := scaled_currentMass_sub_r_le_strictCutError M n ω ht
  have hscaled := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*Real.exp t*C)
  have hfrac' : Real.sqrt N * (θ*C/N) = θ*C/Real.sqrt N := by
    field_simp [hN.ne',hroot.ne']
    rw [Real.sq_sqrt hN.le]
    ring
  have hXi : |centeredRecord M n ω t g| = Real.sqrt N * |A-Z| := by
    rw [centeredRecord, abs_mul, abs_of_nonneg hroot.le]
  have htot : |L - fluidLiveMean M t f| ≤
      |A-Z| + 2*Real.exp t*C*|q-r t| + α*C + θ*C/N := by
    rw [show L-fluidLiveMean M t f = ((A-Z)+(Z-fluidLiveMean M t f)+b)+(R-A) by rw [he]; ring]
    exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add ((abs_add_le ..).trans (add_le_add le_rfl hτ)) hbd)) hfrac)
  change Real.sqrt N * |L - _| ≤ |centeredRecord M n ω t g| + _ + Real.sqrt N * α * C + θ*C/Real.sqrt N
  rw [hXi, ← hfrac']
  apply (mul_le_mul_of_nonneg_left htot hroot.le).trans
  change 2*Real.exp t*C*(Real.sqrt N * |q-r t|) ≤ _ at hscaled
  linarith only [hscaled]

/-- G3.34 at grid time k/N. The cutoff atom of the completed record is a
pathwise upper bound on the mass of the tied live labels. -/
theorem scaled_live_grid_drift_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let N := population n
    let t := (k:ℝ)/N
    let q := currentMass M n ω k
    let P := replacementTest M q f
    Real.sqrt N * |liveMean M.toSamplerData n ω k P - fluidLiveMean M t f| ≤
      |centeredRecord M n ω t (cutTest M q P)| + (2*Real.exp t*C)*strictCutError M n ω t +
      Real.sqrt N * recordMean M n ω k ({x | M.mass x = q}.indicator (1 : Point d → ℝ))*C := by
  intro N t q P
  have hN : 0 < N := by dsimp [N,population]; positivity
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hN.le
  have he : population n * t = k := by change N * ((k:ℝ)/N) = k; field_simp [hN.ne']
  have hk : completed n t = k := by simp [completed,he]
  simpa only [hk, he, sub_self, zero_mul, zero_div, add_zero] using
    scaled_live_drift_le M n ω ht hf hb

/-- G3.35 for a bounded Borel payoff on every realized run. Removing one
label costs at most twice the payoff bound divided by the whole population. -/
theorem abs_survivorBirthMean_sub_liveReplacement_borel (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 f -
      liveMean M.toSamplerData n ω k (replacementTest M (currentMass M n ω k) f)| ≤
      2*C/population n := by
  let D := M.toSamplerData
  let z := deleted D n ω (k+1)
  let g := replacementTest M (currentMass M n ω k) f
  let S := survivorBirthMean D (live D n ω k) (ω.2 k).1 f
  let L := liveMean D n ω k g
  have hq : M.mass z = currentMass M n ω k := ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt n ω k
  have hwalk : walkTest D (D.likelihood z) f = g := by
    funext x
    exact (walkTest_eq_replacementTest M M.likelihood_lt_iff_mass_lt z f hf hb x).trans (by rw [hq])
  have hsum := survivorBirthMean_eq_liveMean_sub_deleted D n ω k f
  change S = (population n * liveMean D n ω k (walkTest D (D.likelihood z) f) -
      walkTest D (D.likelihood z) f z)/(n+1:ℝ) at hsum
  rw [hwalk] at hsum
  have he : (S-L)*population n = S-g z := by
    have h := (eq_div_iff (by positivity : (n+1:ℝ) ≠ 0)).mp hsum
    dsimp only [population,L] at h ⊢
    linarith only [h]
  change |S-L| ≤ _
  have hN : 0 < population n := by unfold population; positivity
  rw [le_div_iff₀ hN, ← abs_of_pos hN, ← abs_mul, he]
  have hS : |S| ≤ C := abs_survivorBirthMean_le D (live D n ω k) (ω.2 k).1 f hb
  have hg : |g z| ≤ C := abs_iterate_attemptTest_le M (currentMass M n ω k) M.T hb z
  exact (abs_sub _ _).trans (by change |S|+|g z| ≤ _; linarith only [hS,hg])

/-- G3.34–35 for the centred conditional drift in G2T.60 at every observation
time. The survivor correction contributes 2C/√N, and an interpolated birth
contributes θC/√N. This includes the prescribed zero drift at a final grid point. -/
theorem abs_recordPredictiveDrift_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    let N := population n
    let k := completed n t
    let q := currentMass M n ω k
    let P := replacementTest M q f
    |recordPredictiveDrift M H n ω t f| ≤
      |centeredRecord M n ω t (cutTest M q P)| +
      (2 * Real.exp t * C) * strictCutError M n ω t +
      Real.sqrt N * recordMean M n ω k ({x | M.mass x = q}.indicator (1 : Point d → ℝ)) * C +
      (2 + (N*t-k)) * C / Real.sqrt N := by
  intro N k q P
  let D := M.toSamplerData
  let S := survivorBirthMean D (live D n ω k) (ω.2 k).1 f
  let L := liveMean D n ω k P
  let θ := N*t-k
  let Z := |centeredRecord M n ω t (cutTest M q P)| + (2*Real.exp t*C)*strictCutError M n ω t +
    Real.sqrt N * recordMean M n ω k ({x | M.mass x = q}.indicator (1 : Point d → ℝ))*C
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hC := (abs_nonneg _).trans (hb 0)
  have hl : Real.sqrt N * |L-fluidLiveMean M t f| ≤ Z+θ*C/Real.sqrt N :=
    scaled_live_drift_le M n ω ht.1 hf hb
  have hs : |S-L| ≤ 2*C/N := abs_survivorBirthMean_sub_liveReplacement_borel M n ω k hf hb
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
  · change |Real.sqrt N*(S-fluidLiveMean M t f)| ≤ _
    rw [abs_mul, abs_of_pos hroot]
    apply (mul_le_mul_of_nonneg_left (abs_sub_le S L _) hroot.le).trans
    rw [mul_add, add_comm, ← h₀]
    exact add_le_add hl (mul_le_mul_of_nonneg_left hs hroot.le)

end NestedSampling
