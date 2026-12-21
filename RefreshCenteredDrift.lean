module

public import RefreshGridExpansion
public import CenteredClassDrift

/-! # Deterministic centering and the integrated strip on scheduled rows (G4.25–28)

Set the trace coefficient to zero in the exact grid birth identity. The
remaining strict-cut strip then involves only the physical input test.
Its time integral is bounded before taking any supremum over the class.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Stationarity for the full fixed number of attempts gives the physical test
in the principal term. The kernel remains only in the strip integral. -/
theorem fluidRecordMean_inflow_exact (hrev : S.Reversible) (t q : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    fluidRecordMean M t (cutTest M q (refreshProduct M S.moves q f)) =
      (r t)⁻¹ * (∫ x, cutTest M q f x ∂M.prior) +
        ∫ x, cutoffErrorDensity M t q x * refreshProduct M S.moves q f x ∂M.prior := by
  have hP : Measurable (refreshProduct M S.moves q f) := measurable_refreshProduct M S.moves S.markov_moves q hf
  have hinv : (∫ x, cutTest M q (refreshProduct M S.moves q f) x ∂M.prior) =
      ∫ x, cutTest M q f x ∂M.prior := by
    let A := {x | M.mass x < q}
    have hm : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
    change (∫ x, A.indicator (refreshProduct M S.moves q f) x ∂M.prior) =
      ∫ x, A.indicator f x ∂M.prior
    rw [integral_indicator hm, integral_indicator hm,
      setIntegral_refreshProduct M S.moves S.markov_moves (S.reversible_moves hrev) q hf hb]
  rw [fluidRecordMean_cutTest_exact M t q hP (abs_refreshProduct_le M S.moves S.markov_moves q hb), hinv]

/-- Half-open mass strip swept between the two strict cuts at event k. -/
def cutoffMassStrip (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : Set ℝ :=
  let q := S.currentMass n ω k
  let b := r ((k:ℝ) / population n)
  Ico (min q b) (max q b)

theorem cutoffMassStrip_subset_timeStrip (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Icc 0 H) {a : ℝ} (ha : a ∈ S.cutoffMassStrip n ω (completed n s)) :
    |r s - a| ≤ (S.scaledCurrentCutoffGrid n H ω + 1 / sqrt (population n)) / sqrt (population n) := by
  let N := population n
  let Q := S.scaledCurrentCutoffGrid n H ω
  let q := S.currentMass n ω (completed n s)
  let b := r ((completed n s:ℝ) / N)
  let η := (Q + 1 / sqrt N) / sqrt N
  have hN : 0 < N := by unfold N population; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hq : |q - r s| ≤ η := (le_div_iff₀' hroot).mpr
    (S.scaledCurrentCutoff_le_grid_add n ω hs)
  have hb : |b - r s| ≤ η := by
    have hw : remainingWeight n (completed n s) = b := by simp [remainingWeight,b,N,r,population,neg_div]
    have hh := remainingWeight_sub_r_bounds n hs.1
    rw [hw] at hh
    rw [abs_of_nonneg hh.1]
    refine hh.2.trans ?_
    calc
      1 / N = (1 / sqrt N) / sqrt N := by field_simp; exact Real.sq_sqrt hN.le
      _ ≤ η := div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (S.scaledCurrentCutoffGrid_nonneg n H ω)) hroot.le
  change a ∈ Ico (min q b) (max q b) at ha
  have hlo : r s - η ≤ a :=
    (le_min (by linarith [(abs_le.mp hq).1]) (by linarith [(abs_le.mp hb).1])).trans ha.1
  have hhi : a ≤ r s + η := ha.2.le.trans
    (max_le (by linarith [(abs_le.mp hq).2]) (by linarith [(abs_le.mp hb).2]))
  change |r s - a| ≤ η
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The absolute prior contribution of one strict-cut strip at a grid point. -/
def cutoffStripMean (n : ℕ) (ω : Noise M.toSamplerData n) (g : Point d → ℝ)
    (k : ℕ) : ℝ :=
  (r ((k:ℝ) / population n))⁻¹ *
    ∫ x in M.mass ⁻¹' S.cutoffMassStrip n ω k, |g x| ∂M.prior

/-- G4.27 in prior coordinates, pathwise for every prefix and one fixed test. -/
theorem integrated_cutoffStripMean_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {g : Point d → ℝ} (hg : Measurable g) {B : ℝ}
    (hb : ∀ x, |g x| ≤ B) :
    IntegrableOn (fun s => S.cutoffStripMean n ω g (completed n s)) (Icc 0 t) ∧
    sqrt (population n) * (∫ s in Icc 0 t, S.cutoffStripMean n ω g (completed n s)) ≤
      2 * exp (2 * H) * (S.scaledCurrentCutoffGrid n H ω + 1 / sqrt (population n)) *
        ∫ x, |g x| ∂M.prior := by
  let N := population n
  let Q := S.scaledCurrentCutoffGrid n H ω
  let η := (Q + 1 / sqrt N) / sqrt N
  let F (s : ℝ) (x : Point d) := if |r s - M.mass x| ≤ η then |g x| else 0
  let Z := fun s => S.cutoffStripMean n ω g (completed n s)
  have hN : 0 < N := by unfold N population; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hQ : 0 ≤ Q := S.scaledCurrentCutoffGrid_nonneg n H ω
  have hη : 0 ≤ η := by unfold η; positivity
  obtain ⟨hi,hle⟩ := integrated_prior_timeStrip_le M t hη hg hb
  have hZ : Measurable Z := (measurable_of_countable (S.cutoffStripMean n ω g)).comp
    (show Measurable (completed n) from (measurable_const.mul measurable_id).nat_floor)
  have hpos (s) : 0 ≤ Z s := mul_nonneg (inv_nonneg.mpr (exp_pos _).le)
    (integral_nonneg fun _ => abs_nonneg _)
  have hdom : ∀ᵐ s ∂volume.restrict (Icc 0 t), Z s ≤ exp H * ∫ x, F s x ∂M.prior := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    let A := M.mass ⁻¹' S.cutoffMassStrip n ω (completed n s)
    have hS : MeasurableSet A := M.measurable_mass measurableSet_Ico
    have hs' : s ∈ Icc 0 H := ⟨hs.1,hs.2.trans ht.2⟩
    have hw : (r ((completed n s:ℝ) / population n))⁻¹ ≤ exp H := by
      rw [r, Real.exp_neg, inv_inv, exp_le_exp]
      refine le_trans ((div_le_iff₀ hN).mpr ?_) hs'.2
      simpa [completed,N,mul_comm] using Nat.floor_le (mul_nonneg hN.le hs.1)
    have hg' : Integrable g M.prior := .of_bound hg.aestronglyMeasurable B (ae_of_all _ hb)
    have htime : MeasurableSet {x | |r s - M.mass x| ≤ η} := by
      have := M.measurable_mass
      exact measurableSet_le (by fun_prop) measurable_const
    have hF : Integrable (F s) M.prior := hg'.abs.indicator htime
    refine mul_le_mul hw ?_ (integral_nonneg fun _ => abs_nonneg _) (exp_pos _).le
    rw [← integral_indicator hS]
    apply integral_mono (hg'.abs.indicator hS) hF
    intro x
    by_cases hx : x ∈ A
    · have he : |r s - M.mass x| ≤ η := S.cutoffMassStrip_subset_timeStrip n ω hs' hx
      rw [indicator_of_mem hx]
      exact (ite_eq_left he).symm.le
    · rw [indicator_of_notMem hx]
      unfold F
      split <;> positivity
  have hi' : Integrable (fun s => exp H * ∫ x, F s x ∂M.prior) (volume.restrict (Icc 0 t)) :=
    Integrable.const_mul hi _
  have hZi : IntegrableOn Z (Icc 0 t) :=
    hi'.mono' hZ.aestronglyMeasurable (by simpa only [Real.norm_of_nonneg (hpos _)] using hdom)
  refine ⟨hZi, (mul_le_mul_of_nonneg_left (integral_mono_ae hZi hi' hdom) hroot.le).trans ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (exp_pos H).le) hroot.le).trans
  have hπ : 0 ≤ ∫ x, |g x| ∂M.prior := integral_nonneg fun _ => abs_nonneg _
  calc
    _ ≤ sqrt N * (exp H * (2 * exp H * η * ∫ x, |g x| ∂M.prior)) := by
      gcongr
      exact ht.2
    _ = _ := by
      change _ = 2 * exp (2 * H) * (Q + 1 / sqrt N) * _
      rw [two_mul H, exp_add]
      unfold η
      field_simp


/-- G4.27 in physical shell coordinates. The endpoint convention on the
half-open interval matches the difference of the strict cuts exactly. -/
theorem integrated_cutoffShellStrip_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {g : Point d → ℝ} (hg : Measurable g) {B : ℝ}
    (hb : ∀ x, |g x| ≤ B) :
    sqrt (population n) * (∫ s in Icc 0 t, (r ((completed n s:ℝ) / population n))⁻¹ *
      ∫ a in (Subtype.val ⁻¹' S.cutoffMassStrip n ω (completed n s) : Set (Ioo (0:ℝ) 1)),
        tau M a (fun x => |g x|) ∂(volume.comap Subtype.val)) ≤
      2 * exp (2 * H) * (S.scaledCurrentCutoffGrid n H ω + 1 / sqrt (population n)) *
        ∫ x, |g x| ∂M.prior := by
  have hi : Integrable g M.prior := .of_bound hg.aestronglyMeasurable B (ae_of_all _ hb)
  have he (s : ℝ) := setIntegral_prior_eq_tau M (s := S.cutoffMassStrip n ω (completed n s))
    measurableSet_Ico (g := fun x => |g x|) (by fun_prop) hi.abs
  simp_rw [← he]
  exact (S.integrated_cutoffStripMean_le n ω ht hg hb).2

/-- Time evaluation of a fixed physical coordinate across one record cell. -/
theorem abs_centeredRecord_cell_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {s : ℝ} (hs : 0 ≤ s) {g : Point d → ℝ} (hg : Measurable g)
    {B : ℝ} (hb : ∀ x, |g x| ≤ B) :
    let N := population n
    let u := (completed n s:ℝ)/N
    |S.centeredRecord n ω u g - S.centeredRecord n ω s g| ≤ 2*B/sqrt N := by
  intro N u
  have hB := (abs_nonneg _).trans (hb 0)
  have hN : 0 < N := by unfold N population; positivity
  have hroot := sqrt_pos.mpr hN
  have hu : 0 ≤ u := by unfold u; positivity
  have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs))
  have hmesh : s-u ≤ 1/N := by
    unfold u
    rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, mul_comm s]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  have hA := S.abs_recordAt_sub_le n ω hu hus hb
  have hν := abs_fluidRecordMean_time_sub_le M hu hus hg hb
  rw [abs_sub_comm, centeredRecord, centeredRecord, ← mul_sub,
    sub_sub_sub_comm, abs_mul, abs_of_pos hroot]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hA hν)) hroot.le).trans ?_
  rw [← two_mul, ← mul_assoc 2]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmesh (by positivity)) hroot.le).trans_eq ?_
  field_simp
  rw [sq_sqrt hN.le]
  ring

/-- G4.28 before the time integral. The actual strip remains inside the
integral for each fixed test. The other three cell errors cost 2B/√N each. -/
theorem abs_recordPredictiveDrift_centered_le (hrev : S.Reversible) (n : ℕ)
    (ω : Noise M.toSamplerData n) {H s : ℝ} (hs : s ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let N := population n
    let k := completed n s
    let q := S.currentMass n ω k
    let Q := S.scaledCurrentCutoffGrid n H ω
    let α := S.historicalAtomMaximum n ⌈N*H⌉₊ ω
    |S.recordPredictiveDrift H n ω s f| ≤
      |S.centeredRecord n ω s (cutTest M q (refreshProduct M S.moves q f))| +
      sqrt N * S.cutoffStripMean n ω f k +
      B * (exp (2*H) * Q^2 / (2*sqrt N) + sqrt N * α + 6 / sqrt N) := by
  intro N k q Q α
  let u := (k:ℝ)/N
  let P := refreshProduct M S.moves q f
  let g := cutTest M q P
  let L := S.liveMean n ω k P
  let A := survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f
  have hB := (abs_nonneg _).trans (hb 0)
  have hN : 0 < N := by unfold N population; positivity
  have hroot := sqrt_pos.mpr hN
  have hu : 0 ≤ u := by unfold u; positivity
  have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1))
  have hk : k ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hN.le)
  have hP : Measurable P := measurable_refreshProduct M S.moves S.markov_moves q hf
  have bP : ∀ x, |P x| ≤ B := abs_refreshProduct_le M S.moves S.markov_moves q hb
  have hg : Measurable g := hP.indicator (measurableSet_lt M.measurable_mass measurable_const)
  have bg (x) : |g x| ≤ B := by by_cases h : M.mass x < q <;> simp [g,cutTest,h,bP,hB]
  have hπ : sqrt N * |fluidLiveMean M u f - fluidLiveMean M s f| ≤ 2*B/sqrt N := by
    have hmesh : s-u ≤ 1/N := by
      unfold u
      rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, mul_comm s]
      exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
    refine (mul_le_mul_of_nonneg_left ((abs_fluidLiveMean_time_sub_le M hu hus hf hb).trans
      (mul_le_mul_of_nonneg_left hmesh (by positivity))) hroot.le).trans_eq ?_
    field_simp
    rw [sq_sqrt hN.le]
    ring
  have hstrip : |gridTraceResidual M n u q 0 f| ≤ sqrt N * S.cutoffStripMean n ω f k := by
    have hr : 0 < r u := exp_pos _
    rw [gridTraceResidual,mul_zero,sub_zero,abs_mul,abs_of_pos (div_pos hroot hr),div_eq_mul_inv,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (abs_prior_cutTest_sub_le_strip M q (r u) hf hb) (by positivity)) hroot.le
  have hR : |S.gridTrimRemainder n ω k P| ≤
      B * (exp (2*H) * Q^2 / (2*sqrt N) + sqrt N * α) := by
    refine (S.abs_gridTrimRemainder_le n ω hk (hs.1.trans hs.2) bP).trans_eq ?_
    dsimp only [gridTrimEnvelope,Q,α,N]
    ring
  have hgrid : sqrt N * (L-fluidLiveMean M u f) =
      S.centeredRecord n ω u g + gridTraceResidual M n u q 0 f + S.gridTrimRemainder n ω k P := by
    have he := S.grid_birth_exact hrev n ω k hf hb 0
    simp only [sub_zero] at he
    dsimp only [L,g,P,q,u,N]
    linear_combination he
  have hgrid' := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (le_rfl : |S.centeredRecord n ω u g| ≤ _) hstrip)) hR)
  rw [← hgrid,abs_mul,abs_of_pos hroot] at hgrid'
  have hXi' : |S.centeredRecord n ω u g| - |S.centeredRecord n ω s g| ≤ 2*B/sqrt N :=
    (abs_sub_abs_le_abs_sub _ _).trans (S.abs_centeredRecord_cell_le n ω hs.1 hg bg)
  have hA : sqrt N * |A-L| ≤ 2*B/sqrt N := S.scaled_survivor_birth_error_le n ω k hb
  apply le_trans (b := sqrt N * |A-fluidLiveMean M s f|)
  · rw [recordPredictiveDrift]
    split
    · rw [abs_zero]; positivity
    · rw [abs_mul, abs_of_pos hroot]
  have htot := mul_le_mul_of_nonneg_left ((abs_sub_le A L (fluidLiveMean M s f)).trans
    (add_le_add le_rfl (abs_sub_le _ (fluidLiveMean M u f) _))) hroot.le
  change _ ≤ |S.centeredRecord n ω s g| + sqrt N * S.cutoffStripMean n ω f k + _
  simp only [div_eq_mul_inv] at htot hA hπ hXi' hgrid' ⊢
  linarith only [htot,hA,hπ,hXi',hgrid']

end NestedSampling.RefreshSchedule
