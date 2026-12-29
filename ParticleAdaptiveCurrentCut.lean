module

public import ParticleAdaptiveMovingModulus
public import MovingCutMeasurability

/-! # Replacing the current random mass by the fluid mass

The two strict tests act on the same interpolated record, with the actual
current maximum held constant throughout each cell. The local modulus and fourth
cutoff moment give the G5.20 estimate used in the proof of G5.21. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {H : ℝ}

/-- Difference of two centered records. At each time the first test uses the
physical cutoff of the completed cloud, the second the fluid mass. -/
def currentCutGap (n : ℕ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  S.centeredRecord n ω t (cutTest M (S.currentMass n ω (completed n t)) f) -
    S.centeredRecord n ω t (cutTest M (r t) f)

variable {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
include hf hb

private theorem currentCutGap_bound (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    |S.currentCutGap n f ω t| ≤ 4*(1+H)*sqrt (population n) := by
  have h (a) := S.movingCutRecord_bound n hf hb ω (⟨t,ht⟩ : ClockInterval H) a
  exact (abs_sub ..).trans ((add_le_add (h _) (h _)).trans_eq (by ring))

theorem le_supError_currentCutGap (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    |S.currentCutGap n f ω t| ≤ supError H (S.currentCutGap n f) ω :=
  le_ciSup (f := fun s : ClockInterval H => |S.currentCutGap n f ω s|)
    ⟨_,forall_mem_range.mpr fun s => S.currentCutGap_bound hf hb n ω s.2⟩ ⟨t,ht⟩

/-- The completed index is locally constant on the right. At a crossing the
moving cut takes its strict value, and the terminal value is included separately. -/
theorem measurable_supError_currentCutGap (n : ℕ) (hH : 0 ≤ H) :
    Measurable (supError H (S.currentCutGap n f)) := by
  apply measurable_supError_of_right hH _ _ (fun ω =>
    ⟨_, fun _ ht => S.currentCutGap_bound hf hb n ω ht⟩)
  · intro t _
    apply Measurable.sub
    · refine S.measurable_centeredRecord_param n measurable_id (t := fun _ => t)
        measurable_const (f := fun ω => cutTest M (S.currentMass n ω (completed n t)) f) ?_
      exact (hf.comp measurable_snd).indicator (measurableSet_lt (M.measurable_mass.comp measurable_snd)
        ((S.measurable_currentMass n (completed n t)).comp measurable_fst))
    · exact S.measurable_centeredRecord_param n measurable_id measurable_const
        (f := fun _ => cutTest M (r t) f) ((movingCut_test_bound M hf hb _).1.comp measurable_snd)
  · intro ω t ht
    apply ContinuousWithinAt.sub
    · let q := S.currentMass n ω (completed n t)
      obtain ⟨hg,bg⟩ := movingCut_test_bound M hf hb q
      have h : ContinuousOn (fun s => S.centeredRecord n ω s (cutTest M q f)) (Icc 0 H) :=
        continuousOn_iff_continuous_domRestrict.mpr (S.continuous_centeredRecord_bounded n ω hH hg bg)
      have hu := (h t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin (mem_of_superset
        (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
      exact hu.tendsto.congr' ((eventually_completed_eq_right n t).mono fun s hs => by simp only [hs,q])
    · simp only [centeredRecord,fluidRecordMean_cutTest]
      exact continuousWithinAt_const.mul ((S.continuousWithinAt_movingCut_recordAt n ω f t).sub
        (continuous_fluidLiveMean_borel M hf hb).continuousWithinAt)

variable {P : Type} (W : WalkFamily M P)

/-- A fixed radius δ = η²/2^(T+1) localizes the two cuts. Outside that
radius the scaled cutoff error squared is at least Nδ². -/
private theorem currentCutGap_local (n : ℕ) (ω : Noise M.toSamplerData n)
    (hH : 0 ≤ H) {η : ℝ} (hη : 0 < η) :
    let δ := η^2 / 2^(M.T+1)
    ‖supError H (S.currentCutGap n f) ω‖ ≤
      S.localMaximum W (fun _ : Fin 1 => f) 0 η n H ω +
      (4*(1+H)/δ^2 / sqrt (population n)) * (S.scaledCurrentCutoffSup n H ω)^2 := by
  intro δ
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hδ : 0 < δ := by unfold δ; positivity
  have hr : 0 < sqrt (population n) := by unfold population; positivity
  rw [supError,Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)]
  apply ciSup_le
  intro t
  by_cases h : dist (S.currentMass n ω (completed n t)) (r t) < δ
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [currentCutGap, ← Real.dist_eq]
    exact S.dist_cutRecord_le_localMaximum W n hf hb ω t (S.currentMass_bounds n ω _)
      ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1)⟩ hη h
  · apply le_add_of_nonneg_of_le (Real.iSup_nonneg fun _ =>
      Real.iSup_nonneg fun _ => abs_nonneg _)
    rw [Real.dist_eq] at h
    have hlarge := (mul_le_mul_of_nonneg_left (le_of_not_gt h) hr.le).trans
      (S.le_scaledCurrentCutoffSup n ω t.2)
    apply (S.currentCutGap_bound hf hb n ω t.2).trans
    calc
      _ = 4*(1+H)/δ^2 / sqrt (population n) * (sqrt (population n)*δ)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlarge 2) (by positivity)

/-- G5.20 for the random current cut and the fluid cut of any given
unit-bounded Borel mark. The time supremum is taken on the original row. -/
theorem currentCutGap_moments (E : S.Envelope H) (hsel : S.Selects W H) (hH : 0 ≤ H) :
    (∀ n, MemLp (supError H (S.currentCutGap n f)) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (supError H (S.currentCutGap n f)) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  constructor
  · intro n
    refine MemLp.of_bound (S.measurable_supError_currentCutGap hf hb n hH).aestronglyMeasurable
      (4*(1+H)*sqrt (population n)) (ae_of_all _ fun ω => ?_)
    rw [supError,Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)]
    exact ciSup_le fun t => S.currentCutGap_bound hf hb n ω t.2
  obtain ⟨B,hB,hQ⟩ := S.scaledCurrentCutoff_moments_order W E hsel 4 (by decide) hH
  apply tendsto_order.2
  refine ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le lpNorm_nonneg,?_⟩
  intro b hpos
  obtain ⟨η,hη,hnear⟩ := (eventually_mem_nhdsWithin.and
    (S.movingCut_parameter_lpNorm W E hsel hH hf hb (half_pos hpos))).exists
  let δ := η^2 / 2^(M.T+1)
  let K (n) := 4*(1+H)/δ^2 / sqrt (population n)
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hk : Tendsto K atTop (𝓝 0) := Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hn) _
  have hlim : Tendsto (fun n => K n * B^2) atTop (𝓝 0) := by simpa using hk.mul_const (B^2)
  filter_upwards [hnear,hlim.eventually_lt_const (half_pos hpos)] with n hx hsmall
  let Q := S.scaledCurrentCutoffSup n H
  let μ := runLaw M.toSamplerData n
  have hm : MemLp Q 4 μ := (hQ n).1
  have hq : lpNorm Q 4 μ ≤ B := (hQ n).2.1
  obtain ⟨hm',hq'⟩ := lpNorm_mul_four_four_le hm hm
  have hK : 0 ≤ K n := by unfold K; positivity
  have htail : lpNorm (K n • (Q*Q)) 2 μ < b/2 := by
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hK]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hq'.trans ((mul_self_le_mul_self lpNorm_nonneg hq).trans_eq (sq B).symm)) hK) hsmall
  refine lt_of_le_of_lt (lpNorm_mono_real (hx.1.add (hm'.const_smul (K n))) ?_) ?_
  · intro ω
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← sq]
    exact S.currentCutGap_local hf hb W n ω hH hη
  · refine lt_of_le_of_lt (lpNorm_add_le hx.1 (by norm_num)) ?_
    exact (add_lt_add_of_le_of_lt hx.2 htail).trans_eq (add_halves b)

end ParticleReview.AdaptiveRule
