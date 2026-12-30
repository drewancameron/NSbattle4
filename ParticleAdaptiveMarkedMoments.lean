module

public import ParticleAdaptiveMarked
public import ParticleRawLiveMoments
import ParticleFamilyTransfer
import MovingCutMeasurability
import BorelBirthBracket

/-! # Uniform moments of adaptive completed signed totals

One measurable nonnegative control dominates the scaled completed total and
the scaled post-replacement live mean of a bounded Borel mark at every time
of the closed horizon. Its row moments of every positive integer order are
bounded uniformly in the population. The proof uses the exact-width
projection, the fixed record of the mark and the two moving cuts behind the
live mean. No shell mean of the mark enters, so no continuity of shell
means is assumed. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology NestedSampling
namespace ParticleReview.AdaptiveRule

variable {d : ℕ} {M : Model d} (A : AdaptiveRule M) {H : ℝ}

/-- Supremum over the closed horizon of the scaled live mean plus that of the
scaled completed total, both on completed events with the exact widths. -/
def markedControl (f : Point d → ℝ) (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  supError H (fun ω s => A.markedLiveFluctuation n ω s f) ω +
  supError H (fun ω s => A.markedFluctuation n ω s f) ω

theorem markedControl_nonneg (f : Point d → ℝ) (H : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : 0 ≤ A.markedControl f H n ω :=
  add_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)
    (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)

/-- Deterministic bound on one row. It only supplies boundedness of the suprema. -/
theorem abs_markedLiveFluctuation_le_crude (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {U : ℝ} (hu : ∀ x, |f x| ≤ U) {t : ℝ} (ht : 0 ≤ t) :
    |A.markedLiveFluctuation n ω t f| ≤ sqrt (population n) * (U + U) := by
  rw [markedLiveFluctuation, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
    (A.abs_liveMean_le n ω _ hu) (abs_fluidMean_borel_le M ht hu))) (sqrt_nonneg _)

theorem abs_markedFluctuation_le_crude (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {U : ℝ} (hu : ∀ x, |f x| ≤ U) (t : ℝ) :
    |A.markedFluctuation n ω t f| ≤ sqrt (population n) * (U + U) := by
  have hi : |∫ x, f x ∂M.prior| ≤ U := by
    simpa using norm_integral_le_of_norm_le_const (μ := M.prior) (f := f) (ae_of_all _ hu)
  rw [markedFluctuation, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
    (A.abs_markedTotal_le n ω _ hu) hi)) (sqrt_nonneg _)

theorem abs_markedLiveFluctuation_le_supError (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {U : ℝ} (hu : ∀ x, |f x| ≤ U) (t : ClockInterval H) :
    |A.markedLiveFluctuation n ω t f| ≤
      supError H (fun ω s => A.markedLiveFluctuation n ω s f) ω :=
  le_ciSup (f := fun s : ClockInterval H => |A.markedLiveFluctuation n ω s f|)
    ⟨_, forall_mem_range.mpr fun s => A.abs_markedLiveFluctuation_le_crude n ω hu s.2.1⟩ t

theorem abs_markedFluctuation_le_supError (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {U : ℝ} (hu : ∀ x, |f x| ≤ U) (t : ClockInterval H) :
    |A.markedFluctuation n ω t f| ≤
      supError H (fun ω s => A.markedFluctuation n ω s f) ω :=
  le_ciSup (f := fun s : ClockInterval H => |A.markedFluctuation n ω s f|)
    ⟨_, forall_mem_range.mpr fun s => A.abs_markedFluctuation_le_crude n ω hu s⟩ t

/-- The control dominates the scaled live mean at every time of the horizon. -/
theorem abs_markedLiveFluctuation_le_control (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {U : ℝ} (hu : ∀ x, |f x| ≤ U) {t : ℝ} (ht : t ∈ Icc 0 H) :
    |A.markedLiveFluctuation n ω t f| ≤ A.markedControl f H n ω :=
  (A.abs_markedLiveFluctuation_le_supError n ω hu ⟨t, ht⟩).trans
    (le_add_of_nonneg_right (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _))

/-- The control dominates the scaled completed total at every time of the horizon. -/
theorem abs_markedFluctuation_le_control (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {U : ℝ} (hu : ∀ x, |f x| ≤ U) {t : ℝ} (ht : t ∈ Icc 0 H) :
    |A.markedFluctuation n ω t f| ≤ A.markedControl f H n ω :=
  (A.abs_markedFluctuation_le_supError n ω hu ⟨t, ht⟩).trans
    (le_add_of_nonneg_left (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _))

theorem abs_centeredRecord_le_supError (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) {U : ℝ} (hu : ∀ x, |f x| ≤ U)
    (t : ClockInterval H) :
    |A.centeredRecord n ω t f| ≤ supError H (fun ω s => A.centeredRecord n ω s f) ω := by
  have hU := (abs_nonneg _).trans (hu 0)
  apply le_ciSup (f := fun s : ClockInterval H => |A.centeredRecord n ω s f|) _ t
  refine ⟨2 * sqrt (population n) * (1+H) * U, forall_mem_range.mpr fun s => ?_⟩
  exact (A.abs_centeredRecord_le n ω s.2.1 hf hu).trans (by gcongr; exact s.2.2)

/-- G5.55 turned into a pathwise envelope. The mesh term is at most 2U on
every row, and the final fractional cell keeps the last grid value. -/
theorem abs_markedFluctuation_le_sups (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) {U : ℝ} (hu : ∀ x, |f x| ≤ U)
    (t : ClockInterval H) :
    |A.markedFluctuation n ω t f| ≤
      2*U + (1+H) * supError H (fun ω s => A.centeredRecord n ω s f) ω +
        H * supError H (fun ω s => A.markedLiveFluctuation n ω s f) ω := by
  have hU := (abs_nonneg _).trans (hu 0)
  let N := population n
  let X := supError H (fun ω s => A.centeredRecord n ω s f) ω
  let V := supError H (fun ω s => A.markedLiveFluctuation n ω s f) ω
  let x := fun s => A.centeredRecord n ω s f
  let v := fun s => A.markedLiveFluctuation n ω s f
  have hX (s : ClockInterval H) : |x s| ≤ X := A.abs_centeredRecord_le_supError n ω hf hu s
  have hV (s : ClockInterval H) : |v s| ≤ V := A.abs_markedLiveFluctuation_le_supError n ω hu s
  have hmesh : 2*U / sqrt N ≤ 2*U := div_le_self (by positivity) (by
    rw [one_le_sqrt]; unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hw {y s : ℝ} (hs : 0 ≤ s) : |r s * y| ≤ |y| := by
    rw [abs_mul, abs_of_pos (show 0 < r s from exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => r s * (x s - v s)) (a := 0) (b := (t:ℝ)) (C := X + V) (fun s hs => by
      rw [uIoc_of_le t.2.1] at hs
      let u : ClockInterval H := ⟨s, hs.1.le, hs.2.trans t.2.2⟩
      exact (hw hs.1.le).trans ((abs_sub ..).trans (add_le_add (hX u) (hV u))))
  rw [sub_zero, abs_of_nonneg t.2.1] at hi
  have hn := add_nonneg ((abs_nonneg _).trans (hX t)) ((abs_nonneg _).trans (hV t))
  have hproj := (abs_add_le (r t * x t) (∫ s in 0..(t:ℝ), r s * (x s - v s))).trans
    (add_le_add ((hw t.2.1).trans (hX t)) (hi.trans (mul_le_mul_of_nonneg_left t.2.2 hn)))
  have h := abs_sub_le (A.markedFluctuation n ω t f)
    (r t * x t + ∫ s in 0..(t:ℝ), r s * (x s - v s)) 0
  simp only [sub_zero] at h
  apply (h.trans (add_le_add (((A.marked_completed_projection n ω hf hu t.2.1).2).trans hmesh)
    hproj)).trans_eq
  change 2*U + (X + (X + V) * H) = 2*U + (1+H) * X + H * V
  ring

theorem measurable_markedLive_supError (hH : 0 ≤ H) (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {U : ℝ} (hu : ∀ x, |f x| ≤ U) :
    Measurable (supError H (fun ω t => A.markedLiveFluctuation n ω t f)) :=
  A.measurable_live_supError hH n hf hu

theorem measurable_markedFluctuation_supError (hH : 0 ≤ H) (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {U : ℝ} (hu : ∀ x, |f x| ≤ U) :
    Measurable (supError H (fun ω t => A.markedFluctuation n ω t f)) := by
  apply measurable_supError_of_right hH
  · intro t _
    exact ((A.measurable_markedTotal n (completed n t) hf).sub_const _).const_mul _
  · intro ω t _
    have hj : Tendsto (fun s => A.markedTotal n ω (completed n s) f) (𝓝[≥] t)
        (𝓝 (A.markedTotal n ω (completed n t) f)) :=
      tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun s hs =>
        congrArg (fun k => A.markedTotal n ω k f) hs.symm)
    exact (hj.sub_const _).const_mul _
  · exact fun ω => ⟨_, fun t _ => A.abs_markedFluctuation_le_crude n ω hu t⟩

theorem measurable_markedControl (hH : 0 ≤ H) (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {U : ℝ} (hu : ∀ x, |f x| ≤ U) :
    Measurable (A.markedControl f H n) :=
  (A.measurable_markedLive_supError hH n hf hu).add
    (A.measurable_markedFluctuation_supError hH n hf hu)

/-- G5.65 for the exact-width signed total and its live mean on any adaptive
row with record and moving-cut moments. One constant works on every row. -/
theorem markedControl_moments (hH : 0 ≤ H) (hrec : A.RecordCutMoments H)
    {f : Point d → ℝ} (hf : Measurable f) {U : ℝ} (hu : ∀ x, |f x| ≤ U)
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp (A.markedControl f H n) p (runLaw M.toSamplerData n) ∧
      lpNorm (A.markedControl f H n) p (runLaw M.toSamplerData n) ≤ C := by
  have hU := (abs_nonneg _).trans (hu 0)
  obtain ⟨C,hC⟩ := hrec (fun _ : Fin 1 => ⟨f,hf,⟨U,hu⟩,false⟩) 0 p hp
  obtain ⟨K,hK⟩ := A.live_sup_moment_order_borel hH hrec hf hu p hp
  have hH1 : 0 ≤ 1+H := by positivity
  refine ⟨2*U + (1+H)*|C| + (1+H)*|K|, by positivity, fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let X := supError H (fun ω s => A.centeredRecord n ω s f)
  let V := supError H (fun ω s => A.markedLiveFluctuation n ω s f)
  let D := (fun _ : Noise M.toSamplerData n => 2*U) + (1+H) • X + (1+H) • V
  have hx : MemLp X p μ := (hC n).1
  have hxc : lpNorm X p μ ≤ C := (hC n).2
  have hv : MemLp V p μ := (hK n).1
  have hvc : lpNorm V p μ ≤ K := (hK n).2
  have hd (ω) : ‖A.markedControl f H n ω‖ ≤ D ω := by
    rw [Real.norm_of_nonneg (A.markedControl_nonneg f H n ω)]
    let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
    have hz : supError H (fun ω s => A.markedFluctuation n ω s f) ω ≤
        2*U + (1+H) * X ω + H * V ω :=
      ciSup_le fun t => A.abs_markedFluctuation_le_sups n ω hf hu t
    change V ω + _ ≤ 2*U + (1+H) * X ω + (1+H) * V ω
    linarith
  have h₁ : MemLp ((fun _ : Noise M.toSamplerData n => 2*U) + (1+H) • X) p μ :=
    (memLp_const _).add (hx.const_smul _)
  have hD : MemLp D p μ := h₁.add (hv.const_smul _)
  have hp' : (1 : ENNReal) ≤ p := by exact_mod_cast hp
  refine ⟨hD.mono' (A.measurable_markedControl hH n hf hu).aestronglyMeasurable
    (ae_of_all _ hd), (lpNorm_mono_real hD hd).trans ?_⟩
  apply (lpNorm_add_le h₁ hp').trans
  refine add_le_add ((lpNorm_add_le (memLp_const _) hp').trans ?_) ?_
  · rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hH1]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hxc.trans (le_abs_self _)) hH1)
    simp [μ, hp.ne', Real.norm_of_nonneg (by positivity : 0 ≤ 2*U)]
  · rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hH1]
    exact mul_le_mul_of_nonneg_left (hvc.trans (le_abs_self _)) hH1

/-- The control is of smaller order than any fixed multiple of root population. -/
theorem markedControl_prob (hH : 0 ≤ H) (hrec : A.RecordCutMoments H)
    {f : Point d → ℝ} (hf : Measurable f) {U : ℝ} (hu : ∀ x, |f x| ≤ U)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | sqrt (population n) * η ≤ A.markedControl f H n ω}) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := A.markedControl_moments hH hrec hf hu 2 (by decide)
  norm_num only [Nat.cast_ofNat] at hC
  let X n := (sqrt (population n))⁻¹ • A.markedControl f H n
  have hx : RowL2 M X := by
    refine ⟨fun n => (hC n).1.const_smul _,
      squeeze_zero (g := fun n => C / sqrt (population n)) (fun _ => lpNorm_nonneg) ?_ ?_⟩
    · intro n
      unfold X
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (hC n).2 (inv_nonneg.mpr (sqrt_nonneg _))).trans_eq
        (div_eq_inv_mul C _).symm
    · have hN : Tendsto population atTop atTop :=
        tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
      exact (tendsto_sqrt_atTop.comp hN).const_div_atTop C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hx.prob η hη)
    (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hb
  exact ((le_inv_mul_iff₀ (by unfold population; positivity :
    0 < sqrt (population n))).mpr hb).trans (le_abs_self _)

/-- At an exact event the stopping gap of a mark is (1+δ) times the remaining
live contribution minus δ times the completed total. Its root-population
distance from the fluid gap is controlled on every row. -/
theorem marked_gap_le_control {f : Point d → ℝ} {U : ℝ} (hu : ∀ x, |f x| ≤ U)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (hk : (k:ℝ) / population n ≤ H) :
    sqrt (population n) *
      |remainingWeight n k * A.liveMean n ω k f - δ * A.markedDeadSum n ω k f -
        ((1+δ) * (r (k / population n) * fluidLiveMean M (k / population n) f) -
          δ * ∫ x, f x ∂M.prior)| ≤ (1+δ) * A.markedControl f H n ω := by
  let s : ClockInterval H := ⟨k / population n, by unfold population; positivity, hk⟩
  have hs : completed n s = k := completed_grid n k
  have hr : r s = remainingWeight n k := by simp [s, r, remainingWeight, population, neg_div]
  have he : sqrt (population n) *
      (remainingWeight n k * A.liveMean n ω k f - δ * A.markedDeadSum n ω k f -
        ((1+δ) * (r s * fluidLiveMean M s f) - δ * ∫ x, f x ∂M.prior)) =
      (1+δ) * (r s * A.markedLiveFluctuation n ω s f) -
        δ * A.markedFluctuation n ω s f := by
    unfold markedLiveFluctuation markedFluctuation markedTotal
    simp only [hs, hr]
    ring
  have h1 : 0 ≤ 1+δ := by positivity
  have hL := A.abs_markedLiveFluctuation_le_supError n ω hu s
  have hZ := A.abs_markedFluctuation_le_supError n ω hu s
  have hr1 : r s ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr s.2.1)
  rw [← abs_of_nonneg (sqrt_nonneg (population n)), ← abs_mul]
  change |sqrt (population n) *
      (remainingWeight n k * A.liveMean n ω k f - δ * A.markedDeadSum n ω k f -
        ((1+δ) * (r s * fluidLiveMean M s f) - δ * ∫ x, f x ∂M.prior))| ≤ _
  rw [he]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg hδ,
    abs_of_pos (show 0 < r s from exp_pos _), markedControl, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hr1).trans hL) h1)
    ((mul_le_mul_of_nonneg_right (by linarith : δ ≤ 1+δ) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hZ h1))

end ParticleReview.AdaptiveRule

namespace ParticleReview
variable {d : ℕ} (M : Model d) {κ H : ℝ}

/-- All positive integer moments of the control on the empirical raw row and
on its oracle row, each under its own law. -/
theorem raw_markedControl_moments (hκ : 0 < κ) (hH : 0 ≤ H) {S : AdaptiveRule M}
    (hS : S = rawRule M κ ∨ S = rawOracleRule M κ)
    {f : Point d → ℝ} (hf : Measurable f) {U : ℝ} (hu : ∀ x, |f x| ≤ U)
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp (S.markedControl f H n) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.markedControl f H n) p (runLaw M.toSamplerData n) ≤ C :=
  S.markedControl_moments hH (raw_recordCut_moments_both M hκ hH hS) hf hu p hp

theorem raw_markedControl_prob (hκ : 0 < κ) (hH : 0 ≤ H) {S : AdaptiveRule M}
    (hS : S = rawRule M κ ∨ S = rawOracleRule M κ)
    {f : Point d → ℝ} (hf : Measurable f) {U : ℝ} (hu : ∀ x, |f x| ≤ U)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | sqrt (population n) * η ≤ S.markedControl f H n ω}) atTop (𝓝 0) :=
  S.markedControl_prob hH (raw_recordCut_moments_both M hκ hH hS) hf hu hη

end ParticleReview
