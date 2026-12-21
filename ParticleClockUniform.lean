module

public import ParticleClockFit
import InitialObservationCLT
import RecordCutSupMoments
import SimplexL2

/-! # Reducing the uniform clock variance fit to a fixed-time probability limit

Only the law of large numbers for the diagonal family Gram statistic is an
input. The limiting modulus and uniform integrability follow from the family
birth bounds on the original rows.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

def cutVariance (t : ℝ) : ℝ :=
  let c := cutTest M (r t) (fun _ => 1)
  refreshXiCov M S.moves t c t c

def gramTarget (t : ℝ) : ℝ := 1 + t + cutVariance S t

/-- Fixed-time LLN needed for the clock diagonal, without uniformity or moments. -/
def FamilyGramLLN : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |familyGram S n ω t - gramTarget S t|}) atTop (𝓝 0)

private def cubeBound (H : ℝ) := Real.exp (2*H*(2^(3:ℕ)-1))

private theorem mesh_limit :
    Tendsto (fun n => 1/population n) atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact hN.const_div_atTop _

private def gramError (t : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  familyGram S n ω t - gramTarget S t

private theorem gramError_moments {t : ℝ} (ht : 0 ≤ t) (p n : ℕ) :
    Integrable (fun ω => gramError S t n ω ^ p) (runLaw M.toSamplerData n) ∧
      (∫ ω, gramError S t n ω ^ p ∂runLaw M.toSamplerData n) ≤
      2^p*(Real.exp (2*t*(2^(2*p)-1)) + |gramTarget S t|^p) := by
  refine familyEnvelope_moment_bound S ht 2 p n ((measurable_familyGram S n t).sub_const _)
    (abs_nonneg _) (fun ω => ?_)
  obtain ⟨ha,hb⟩ := familyGram_bounds S n ω (le_refl t)
  exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg ha).trans_le hb) le_rfl)

private theorem gramError_limit (h : FamilyGramLLN S) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ ω, gramError S t n ω ^ 2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  have hz : TendstoInDistribution (fun _ _ => (0:ℝ)) atTop (fun _ => (0:ℝ))
      (runLaw M.toSamplerData) (runLaw M.toSamplerData 0) := by
    refine ⟨fun _ => aemeasurable_const,aemeasurable_const,?_⟩
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun n => Subtype.ext ?_
    simp [Measure.map_const]
  have hd : TendstoInDistribution (gramError S t) atTop (fun _ => (0:ℝ))
      (runLaw M.toSamplerData) (runLaw M.toSamplerData 0) :=
    tendstoInDistribution_of_row_perturbation hz
      (fun n => (measurable_familyGram S n t).sub_const _) (fun _ => measurable_const)
      (fun ε hε => by simpa only [gramError,sub_zero,Real.norm_eq_abs] using h t ht ε hε)
  have hi := integral_tendsto_of_dist_and_row_sq_bound (hd.continuous_comp (continuous_id.pow 2))
    (B := 2^(4:ℕ)*(Real.exp (2*t*(2^(2*4:ℕ)-1)) + |gramTarget S t|^(4:ℕ)))
    (fun n => by simpa only [Function.comp_apply,Pi.pow_apply,id_eq,← pow_mul] using gramError_moments S ht 4 n)
  simpa using hi.2

private theorem three_sq (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

/-- The pointwise law alone forces a continuous limit with a concrete modulus. -/
theorem gramTarget_modulus (h : FamilyGramLLN S) {t s : ℝ}
    (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H) :
    (gramTarget S t - gramTarget S s)^2 ≤ 24 * |t-s| * Real.exp (2*H*(2^(3:ℕ)-1)) := by
  have hH := ht.1.trans ht.2
  let c n := 8*(|t-s|+1/population n)
  let T n := (∫ ω, gramError S t n ω ^ 2 ∂runLaw M.toSamplerData n)
  let U n := (∫ ω, gramError S s n ω ^ 2 ∂runLaw M.toSamplerData n)
  have hl : Tendsto (fun n => 3*(T n + c n*cubeBound H + U n)) atTop
      (𝓝 (24 * |t-s| * Real.exp (2*H*(2^(3:ℕ)-1)))) := by
    have hlim := (((gramError_limit S h ht.1).add
      (((mesh_limit.const_add |t-s|).const_mul 8).mul_const (cubeBound H))).add
      (gramError_limit S h hs.1)).const_mul 3
    convert hlim using 2
    simp only [cubeBound]
    ring
  apply ge_of_tendsto hl
  refine Eventually.of_forall fun n => ?_
  let μ := runLaw M.toSamplerData n
  let A := familyEnvelope S H 3 n
  have hi := (gramError_moments S ht.1 2 n).1
  have hj := (gramError_moments S hs.1 2 n).1
  have hA : Integrable A μ ∧ (∫ ω, A ω ∂μ) ≤ cubeBound H := familyRecordCount_average_moments S hH 3 n
  have hc : 0 ≤ c n := by dsimp [c,population]; positivity
  have hbd (ω : Noise M.toSamplerData n) :
      (gramTarget S t-gramTarget S s)^2 ≤ 3*(gramError S t n ω^2 + c n*A ω + gramError S s n ω^2) := by
    have he : gramTarget S t-gramTarget S s = -gramError S t n ω +
        (familyGram S n ω t-familyGram S n ω s) + gramError S s n ω := by
      unfold gramError; ring
    rw [he]
    apply (three_sq _ _ _).trans
    rw [neg_sq]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (familyGram_modulus S n ω ht hs)) le_rfl) (by norm_num)
  have hb := integral_mono (μ := μ) (integrable_const _)
    (((hi.add (hA.1.const_mul (c n))).add hj).const_mul 3) hbd
  rw [integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_add' (hi.add (hA.1.const_mul (c n))) hj,integral_add' hi (hA.1.const_mul _),integral_const_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA.2 hc)) le_rfl) (by norm_num))

theorem continuousOn_gramTarget (h : FamilyGramLLN S) (H : ℝ) :
    ContinuousOn (gramTarget S) (Icc 0 H) := by
  intro s hs
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hc : 0 < cubeBound H := Real.exp_pos _
  refine ⟨ε^2/(24*cubeBound H),by positivity,?_⟩
  intro t ht hts
  rw [Real.dist_eq] at hts ⊢
  apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  apply (gramTarget_modulus S h ht hs).trans_lt
  simpa only [cubeBound,mul_comm,mul_left_comm,mul_assoc] using
    (lt_div_iff₀ (by positivity : 0 < 24*cubeBound H)).mp hts

private def fitError (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  clockFit S n ω t - cutVariance S t

private theorem fitError_regular (h : FamilyGramLLN S) (hH : 0 ≤ H) (n : ℕ) :
    (∀ ω, BddAbove (range fun t : ClockInterval H => |fitError S n ω t|)) ∧
    Measurable (supError H (fitError S n)) ∧
    Integrable (fun ω => supError H (fitError S n) ω ^ 2) (runLaw M.toSamplerData n) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hc : ContinuousOn (cutVariance S) (Icc 0 H) := by
    have he : cutVariance S = fun t => gramTarget S t - (1+t) := by
      ext t
      simp [gramTarget]
    rw [he]
    exact (continuousOn_gramTarget S h H).sub (continuousOn_const.add continuousOn_id)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hc0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl,hH⟩)
  have hd (ω) (t : ℝ) (ht : t ∈ Icc 0 H) :
      |fitError S n ω t| ≤ familyEnvelope S H 2 n ω + (1+H+C) :=
    (abs_sub _ _).trans ((add_le_add (clockFit_bound S n ω ht) (hC _ ht)).trans_eq (add_assoc ..))
  have hm : Measurable (supError H (fitError S n)) := by
    apply measurable_supError_of_right hH (fun t _ => (measurable_clockFit S n t).sub_const _)
      _ (fun ω => ⟨_,hd ω⟩)
    intro ω t ht
    exact (clockFit_right S n ω t).sub ((hc t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
  refine ⟨fun ω => ⟨_,forall_mem_range.mpr fun t => hd ω _ t.2⟩,hm,?_⟩
  exact (familyEnvelope_moment_bound S hH 2 2 n hm (by positivity : 0 ≤ 1+H+C)
    (fun ω => by
      rw [abs_of_nonneg (show 0 ≤ supError H (fitError S n) ω from
        Real.iSup_nonneg fun _ => abs_nonneg _)]
      exact ciSup_le fun t : ClockInterval H => hd ω _ t.2)).1

private theorem four_sq (x y z a : ℝ) :
    (x+y+z+a)^2 ≤ 4*(x^2+y^2+z^2+a^2) := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (z-a),sq_nonneg (x+y-(z+a))]

private theorem fitError_grid_point (h : FamilyGramLLN S) {t s δ : ℝ}
    (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H) (hd : |t-s| ≤ δ)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    (fitError S n ω t)^2 ≤ 4*((1/population n)^2 +
      8*(δ+1/population n)*familyEnvelope S H 3 n ω +
      24*δ*cubeBound H + gramError S s n ω ^ 2) := by
  let x := clockFit S n ω t - (familyGram S n ω t - 1 - t)
  have he : fitError S n ω t = x + (familyGram S n ω t-familyGram S n ω s) +
      (gramTarget S s-gramTarget S t) + gramError S s n ω := by
    unfold x fitError gramError gramTarget
    ring
  obtain ⟨h0,hx⟩ := clockFit_floor_error S n ω ht.1
  rw [he]
  apply (four_sq _ _ _ _).trans
  have hg := familyGram_modulus S n ω ht hs
  have hk := gramTarget_modulus S h hs ht
  rw [abs_sub_comm s] at hk
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (add_le_add (pow_le_pow_left₀ h0 hx 2) (hg.trans ?_)) (hk.trans ?_)) le_rfl) (by norm_num)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl)
      (by norm_num)) (familyEnvelope_nonneg S H 3 n ω)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (Real.exp_pos _).le

private theorem fitError_grid (h : FamilyGramLLN S) (hH : 0 ≤ H) {δ : ℝ} (hδ : 0 < δ)
    (A : Finset ℝ) (ha : ∀ s ∈ A, s ∈ Icc 0 H)
    (hnet : ∀ t ∈ Icc 0 H, ∃ s ∈ A, |t-s| ≤ δ) (n : ℕ) :
    (∫ ω, supError H (fitError S n) ω ^ 2 ∂runLaw M.toSamplerData n) ≤
      4*((1/population n)^2 + 8*(δ+1/population n)*cubeBound H + 24*δ*cubeBound H +
        ∑ s ∈ A, ∫ ω, gramError S s n ω ^ 2 ∂runLaw M.toSamplerData n) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let μ := runLaw M.toSamplerData n
  let m := 1/population n
  let c := 8*(δ+m)
  let d₀ := 24*δ*cubeBound H
  let Y := familyEnvelope S H 3 n
  let W := fun ω => ∑ s ∈ A, gramError S s n ω ^ 2
  let R := fun ω => 4*(m^2 + c*Y ω + d₀ + W ω)
  have hc : 0 ≤ c := by dsimp [c,m,population]; positivity
  have hd₀ : 0 ≤ d₀ := by dsimp [d₀,cubeBound]; positivity
  have hY : Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ cubeBound H :=
    familyRecordCount_average_moments S hH 3 n
  have hi s (hs : s ∈ A) := (gramError_moments S (ha s hs).1 2 n).1
  have hw : Integrable W μ := integrable_finsetSum A hi
  have hu := (integrable_const (μ := μ) (m^2)).add (hY.1.const_mul c)
  have hv := hu.add (integrable_const d₀)
  have hr : Integrable R μ := (hv.add hw).const_mul _
  have hdom (ω) : supError H (fitError S n) ω ^ 2 ≤ R ω := by
    have hy : 0 ≤ Y ω := familyEnvelope_nonneg S H 3 n ω
    have hw0 : 0 ≤ W ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hr0 : 0 ≤ R ω := by dsimp [R]; positivity
    have hs0 : 0 ≤ supError H (fitError S n) ω := Real.iSup_nonneg fun _ => abs_nonneg _
    apply (Real.le_sqrt hs0 hr0).mp
    apply ciSup_le
    intro t
    rw [Real.le_sqrt (abs_nonneg _) hr0, sq_abs]
    obtain ⟨s,hs,hm⟩ := hnet t t.2
    exact (fitError_grid_point S h t.2 (ha _ hs) hm n ω).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Finset.single_le_sum (f := fun s => gramError S s n ω ^ 2) (fun _ _ => sq_nonneg _) hs))
        (by norm_num))
  apply (integral_mono (fitError_regular S h hH n).2.2 hr hdom).trans
  unfold R
  rw [integral_const_mul]
  let U : Noise M.toSamplerData n → ℝ := fun _ => m^2
  let V : Noise M.toSamplerData n → ℝ := fun ω => c*Y ω
  let T : Noise M.toSamplerData n → ℝ := fun _ => d₀
  change (4:ℝ) * (∫ ω, (U+V+T+W) ω ∂μ) ≤ _
  rw [integral_add' hv hw,integral_add' hu (integrable_const _),
    integral_add' (integrable_const _) (hY.1.const_mul _),integral_const,integral_const,
    probReal_univ,one_smul,one_smul,integral_const_mul]
  unfold W
  rw [integral_finsetSum _ hi]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hY.2 hc)) le_rfl) le_rfl) (by norm_num)

private theorem fitError_limit (h : FamilyGramLLN S) (hH : 0 ≤ H) :
    Tendsto (fun n => ∫ ω, supError H (fitError S n) ω ^ 2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  have hc : 0 < cubeBound H := Real.exp_pos _
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩
  intro ε hε
  let δ := ε/(256*cubeBound H)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A,ha,hfin,hcov⟩ :=
    (isCompact_Icc : IsCompact (Icc (0:ℝ) H)).finite_cover_balls hδ
  let G := hfin.toFinset
  have hg (s) (hs : s ∈ G) : s ∈ Icc 0 H := ha (hfin.mem_toFinset.mp hs)
  have hnet (t) (ht : t ∈ Icc 0 H) : ∃ s ∈ G, |t-s| ≤ δ := by
    obtain ⟨s,hs,hd⟩ := mem_iUnion₂.mp (hcov ht)
    exact ⟨s,hfin.mem_toFinset.mpr hs,(Real.dist_eq t s).symm.trans_le (Metric.mem_ball.mp hd).le⟩
  have hsum : Tendsto (fun n => ∑ s ∈ G, ∫ ω, gramError S s n ω ^ 2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum G (fun s hs => gramError_limit S h (hg s hs).1)
  have hlim := ((((mesh_limit.pow 2).add (((mesh_limit.const_add δ).const_mul 8).mul_const
    (cubeBound H))).add_const (24*δ*cubeBound H)).add hsum).const_mul 4
  have hl : 4*((0:ℝ)^2 + 8*(δ+0)*cubeBound H + 24*δ*cubeBound H + 0) < ε := by
    dsimp only [δ]
    field_simp
    linarith
  filter_upwards [hlim.eventually_lt_const hl] with n hn
  exact (fitError_grid S h hH hδ G hg hnet n).trans_lt hn

/-- A fixed-time law in probability suffices for the full time supremum in row
L². This implication uses all initial labels and the actual completed clock. -/
theorem clockFit_uniform_of_familyGramLLN (h : FamilyGramLLN S) (hH : 0 ≤ H) :
    UniformRowL2 M H (fun n ω t => clockFit S n ω t - cutVariance S t) := by
  have hr n := fitError_regular S h hH n
  refine ⟨fun n => (hr n).1,fun n =>
    (memLp_two_iff_integrable_sq (hr n).2.1.aestronglyMeasurable).mpr (hr n).2.2,?_⟩
  have hl := (fitError_limit S h hH).sqrt
  rw [Real.sqrt_zero] at hl
  refine hl.congr (fun n => ?_)
  rw [← lpNorm_two_sq_eq_integral_sq _ (hr n).2.1, Real.sqrt_sq lpNorm_nonneg]
  rfl

theorem clockFitConsistency_of_familyGramLLN (h : S.Reversible → FamilyGramLLN S) :
    ClockFitConsistency S :=
  fun hrev _ hH => clockFit_uniform_of_familyGramLLN S (h hrev) hH

end ParticleReview
