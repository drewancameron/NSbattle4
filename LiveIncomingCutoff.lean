module

public import CutoffMassCompanion
public import MovingCutModulusLimit

/-! # Incoming moving records and the current cutoff (G5.35) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

/-- The moving cut at time zero acts as the identity on the physical space. -/
theorem cutTest_r_zero (M : Model d) (f : Point d → ℝ) : cutTest M (r 0) f = f := by
  funext x
  simp [r, cutTest, M.mass_lt_one]

/-- The deviation of the strict moving record from its original initial value,
on the entire closed incoming interval. -/
def incomingMovingCutSup (M : Model d) (n : ℕ) (δ : ℝ) (f : Point d → ℝ) :=
  supError δ (fun ω t => centeredRecord M n ω t (cutTest M (r t) f) - centeredRecord M n ω 0 f)

/-- The last term of G5.35, for every bounded Borel leaf. The estimate uses the
strict time modulus on a fixed horizon containing the shrinking intervals. -/
theorem incomingMovingCutSup_lpNorm (M : Model d) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      MemLp (incomingMovingCutSup M n δ f) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (incomingMovingCutSup M n δ f) 2 (runLaw M.toSamplerData n) ≤ ε := by
  obtain ⟨η,hη,hmod⟩ := (eventually_mem_nhdsWithin.and
    (movingCut_timeModulus_lpNorm M (H := 1) zero_le_one hf hb hε)).exists
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min hη zero_lt_one))] with δ hδ hsmall
  have hδ' : 0 ≤ δ := le_of_lt hδ
  have hη' : δ < η := (lt_min_iff.mp hsmall).1
  have h₁ : δ ≤ 1 := (lt_min_iff.mp hsmall).2.le
  let t₀ : ClockInterval 1 := ⟨0,le_rfl,zero_le_one⟩
  let : Nonempty (ClockInterval δ) := ⟨⟨0,le_rfl,hδ'⟩⟩
  filter_upwards [hmod] with n hn
  let V := movingCutRecord (H := 1) M n f
  have he (ω) : V ω t₀ = centeredRecord M n ω 0 f := by
    change centeredRecord M n ω 0 (cutTest M (r 0) f) = _
    rw [cutTest_r_zero]
  have hpoint ω t (ht : t ∈ Icc 0 δ) :
      |centeredRecord M n ω t (cutTest M (r t) f) - centeredRecord M n ω 0 f| ≤
        timeModulus (V ω) η := by
    let s : ClockInterval 1 := ⟨t, ht.1, ht.2.trans h₁⟩
    have hst : dist s t₀ < η := by
      change |t - 0| < η
      rw [sub_zero,abs_of_nonneg ht.1]
      exact ht.2.trans_lt hη'
    change |V ω s - centeredRecord M n ω 0 f| ≤ _
    simpa only [Real.dist_eq,he] using dist_le_timeModulus
      (f := V ω) ⟨_,fun u => movingCutRecord_bound M n hf hb ω u (r u)⟩ hst
  have hm : Measurable (incomingMovingCutSup M n δ f) := by
    apply measurable_supError_of_right hδ' _ _ (fun ω => ⟨_,hpoint ω⟩)
    · intro t _
      apply Measurable.sub
      · exact measurable_centeredRecord_param M n measurable_id measurable_const
          (f := fun _ => cutTest M (r t) f) ((movingCut_test_bound M hf hb _).1.comp measurable_snd)
      · exact measurable_centeredRecord_param M n measurable_id measurable_const
          (f := fun _ => f) (hf.comp measurable_snd)
    · intro ω t _
      simp only [centeredRecord,fluidRecordMean_cutTest]
      exact (continuousWithinAt_const.mul ((continuousWithinAt_movingCut_recordAt M n ω f t).sub
        (continuous_fluidLiveMean_borel M hf hb).continuousWithinAt)).sub continuousWithinAt_const
  have hbound ω : ‖incomingMovingCutSup M n δ f ω‖ ≤ timeModulus (V ω) η := by
    unfold incomingMovingCutSup supError
    rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval δ => abs_nonneg _)]
    exact ciSup_le fun s : ClockInterval δ => hpoint ω s s.2
  exact ⟨hn.1.mono' hm.aestronglyMeasurable (ae_of_all _ hbound),
    (lpNorm_mono_real hn.1 hbound).trans hn.2⟩

private theorem initial_centered_one (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) :
    centeredRecord M n ω 0 (fun _ => 1) = 0 := by
  rw [← cutTest_r_zero M (fun _ => 1),centeredRecord,fluidRecordMean_cutTest,
    fluidLiveMean_one M le_rfl,cutTest_r_zero,recordAt_const]
  norm_num

/-- The third term of G5.35. The current mass always uses the completed-event
live cloud, including the actual initial maximum. -/
theorem scaledCurrentCutoffSup_incoming_lpNorm (M : Model d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      lpNorm (scaledCurrentCutoffSup M n δ) 2 (runLaw M.toSamplerData n) ≤ ε := by
  let f := fun _ : Point d => (1:ℝ)
  have hf : Measurable f := measurable_const
  have hb (x) : |f x| ≤ 1 := abs_one.le
  filter_upwards [self_mem_nhdsWithin, incomingMovingCutSup_lpNorm M hf hb (half_pos hε)]
    with δ hδ hsmall
  have hp : 0 ≤ δ := le_of_lt hδ
  let : Nonempty (ClockInterval δ) := ⟨⟨0,le_rfl,hp⟩⟩
  obtain ⟨hmi,hml⟩ := cutoffMassError_vanishesInL2 M hp .current
  let A n := supError δ (cutoffMassError M .current n)
  let Z n := incomingMovingCutSup M n δ f
  let μ := runLaw M.toSamplerData
  have hm n : Measurable (A n) := measurable_sup_cutoffMassError M .current n hp
  have hmem n : MemLp (A n) 2 (μ n) :=
    (memLp_two_iff_integrable_sq (hm n).aestronglyMeasurable).mpr (hmi n)
  have he n : errorNorm (μ n) δ 2 (cutoffMassError M .current n) = lpNorm (A n) 2 (μ n) := by
    rw [errorNorm,← lpNorm_two_sq_eq_integral_sq _ (hm n),
      pow_rpow_inv_natCast lpNorm_nonneg (by norm_num)]
  have hl : Tendsto (fun n => lpNorm (A n) 2 (μ n)) atTop (𝓝 0) := by
    simpa only [← he] using hml
  filter_upwards [hsmall,hl.eventually_lt_const (half_pos hε)] with n hn ha
  have hbound (ω) : ‖scaledCurrentCutoffSup M n δ ω‖ ≤ (A n + Z n) ω := by
    let X (t : ClockInterval δ) := centeredRecord M n ω t (cutTest M (r t) f)
    have hx (t : ClockInterval δ) := movingCutRecord_bound M n hf hb ω t (r t)
    have hx' (t : ClockInterval δ) : |X t| ≤ Z n ω := by
      have heq : Z n ω = ⨆ s : ClockInterval δ, |X s| := by
        simp only [Z,incomingMovingCutSup,supError,f,initial_centered_one,sub_zero,X]
      rw [heq]
      exact le_ciSup ⟨_,forall_mem_range.mpr hx⟩ t
    have hterm (t : ClockInterval δ) : |r t * X t| ≤ |X t| := by
      rw [abs_mul,abs_of_pos (show 0 < r t from exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1))
    have hE (t : ClockInterval δ) : cutoffMassError M .current n ω t =
        sqrt (population n) * (currentMass M n ω (completed n t) - r t) + r t * X t := by
      simp only [X,centeredRecord,fluidRecordMean_cutTest,f,fluidLiveMean_one M t.2.1,cutoffMassError]
    have hEd (t : ClockInterval δ) : |cutoffMassError M .current n ω t| ≤ A n ω := by
      apply le_ciSup (f := fun t : ClockInterval δ => |cutoffMassError M .current n ω t|) _ t
      refine ⟨scaledCurrentCutoffSup M n δ ω + Z n ω,forall_mem_range.mpr fun s => ?_⟩
      rw [hE]
      refine (abs_add_le ..).trans (add_le_add ?_ ((hterm s).trans (hx' s)))
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
      exact le_scaledCurrentCutoffSup M n ω s.2
    change ‖⨆ t : ClockInterval δ, sqrt (population n) * |currentMass M n ω (completed n t) - r t|‖ ≤ _
    rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ => mul_nonneg (sqrt_nonneg _) (abs_nonneg _))]
    apply ciSup_le
    intro t
    rw [← abs_of_nonneg (sqrt_nonneg _) ,← abs_mul,
      show sqrt (population n) * (currentMass M n ω (completed n t) - r t) =
        cutoffMassError M .current n ω t - r t * X t by rw [hE]; ring]
    exact (abs_sub ..).trans (add_le_add (hEd t) ((hterm t).trans (hx' t)))
  exact (lpNorm_mono_real ((hmem n).add hn.1) hbound).trans
    ((lpNorm_add_le (hmem n) (by norm_num)).trans ((add_le_add ha.le hn.2).trans_eq (add_halves ε)))

/-- G5.34–35 for the maximum over completed grid points in the incoming interval. -/
theorem scaledCurrentCutoffGrid_incoming_lpNorm (M : Model d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      lpNorm (scaledCurrentCutoffGrid M n δ) 2 (runLaw M.toSamplerData n) ≤ ε := by
  filter_upwards [self_mem_nhdsWithin, scaledCurrentCutoffSup_incoming_lpNorm M hε] with δ hδ hsup
  filter_upwards [hsup] with n hn
  apply le_trans _ hn
  apply lpNorm_mono_real (scaledCurrentCutoffSup_moment M n (le_of_lt hδ)).1
  intro ω
  rw [norm_of_nonneg (scaledCurrentCutoffGrid_nonneg M n δ ω)]
  exact scaledCurrentCutoffGrid_le_sup M n (le_of_lt hδ) ω

/-- All four terms of G5.35, with square integrability under the physical row
laws. The constant-one moving record starts at zero and needs no centering
increment. This qualitative limit follows from the G5.30 time modulus. -/
theorem incoming_movingCut_and_cutoff_moments (M : Model d) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let μ := runLaw M.toSamplerData n
      let A := supError δ (fun ω t => centeredRecord M n ω t (cutTest M (r t) (fun _ => 1)))
      let Q := scaledCurrentCutoffGrid M n δ
      let S := scaledCurrentCutoffSup M n δ
      let Z := incomingMovingCutSup M n δ f
      MemLp A 2 μ ∧ MemLp Q 2 μ ∧ MemLp S 2 μ ∧ MemLp Z 2 μ ∧
        lpNorm A 2 μ + lpNorm Q 2 μ + lpNorm S 2 μ + lpNorm Z 2 μ ≤ ε := by
  have hp : 0 < ε/4 := by positivity
  filter_upwards [self_mem_nhdsWithin, incomingMovingCutSup_lpNorm M (f := fun _ => 1)
    measurable_const (fun _ => abs_one.le) hp, scaledCurrentCutoffGrid_incoming_lpNorm M hp,
    scaledCurrentCutoffSup_incoming_lpNorm M hp, incomingMovingCutSup_lpNorm M hf hb hp]
    with δ hδ hA hQ hS hZ
  have hd : 0 ≤ δ := le_of_lt hδ
  filter_upwards [hA,hQ,hS,hZ] with n ha hq hs hz
  intro μ A Q S Z
  have he : incomingMovingCutSup M n δ (fun _ => 1) = A := by
    simp only [incomingMovingCutSup,initial_centered_one,sub_zero,A]
  rw [he] at ha
  have hm := (scaledCurrentCutoffSup_moment M n hd).1
  have hmq : MemLp Q 2 μ := hm.mono' (measurable_scaledCurrentCutoffGrid M n δ).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [norm_of_nonneg (scaledCurrentCutoffGrid_nonneg M n δ ω)]
      exact scaledCurrentCutoffGrid_le_sup M n hd ω)
  exact ⟨ha.1,hmq,hm,hz.1, (add_le_add (add_le_add (add_le_add ha.2 hq) hs) hz.2).trans_eq (by ring)⟩

end NestedSampling
