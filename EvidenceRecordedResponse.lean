module

public import EvidenceRecordedBirthVariance
public import EvidenceFittedResponse

/-! # Response substitution on the very clouds used to fit the response

The error budget is evaluated on the recorded initial cloud and on the
post-replacement live clouds. No independence from the run is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

private theorem square_change {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x*x - y*y| ≤ 2*B*|x-y| := by
  rw [show x*x-y*y = (x+y)*(x-y) by ring, abs_mul, two_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (add_le_add hx hy)) (abs_nonneg _)

/-- Pathwise continuity of the empirical population variance in the empirical
mean absolute error. Both tests may be chosen after seeing the cloud. -/
theorem abs_recordedLiveVariance_sub_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (s : ℝ) {f g : Point d → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ B) :
    |recordedLiveVariance M n ω s f - recordedLiveVariance M n ω s g| ≤
      4*B*liveMean M.toSamplerData n ω (completed n s) (fun x => |f x - g x|) := by
  let L := liveMean M.toSamplerData n ω (completed n s)
  let D := L (fun x => |f x - g x|)
  have hB := (abs_nonneg _).trans (hf 0)
  have h1 : |L f - L g| ≤ D := by
    unfold D L liveMean
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+2)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have h2 : |L (fun x => f x*f x) - L (fun x => g x*g x)| ≤ 2*B*D := by
    unfold D L liveMean
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+2),
      ← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ => square_change (hf _) (hg _))) (by positivity)
  have h3 := (square_change (abs_recordedLiveMean_le M n ω s hf)
    (abs_recordedLiveMean_le M n ω s hg)).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  unfold recordedLiveVariance testCov
  rw [sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add h2 h3).trans_eq
    (show 2*B*D + 2*B*D = 4*B*D by ring))

/-- Initial plus integrated recorded variance for any supplied response. -/
def recordedResponseVariance (M : Model d) (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (F : ℝ → Point d → ℝ) : ℝ :=
  recordedLiveVariance M n ω 0 (F 0) + recordedBirthVariance M n ω H F

/-- The initial error and the time integral of the empirical errors on the
same realized clouds. Only times in [0,H] enter this expression. -/
def recordedResponseError (M : Model d) (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (F : ℝ → Point d → ℝ) : ℝ :=
  let D := fun s => liveMean M.toSamplerData n ω (completed n s)
    (fun x => |F s x - evidenceResponse M s H x|)
  D 0 + ∫ s in Ioo 0 H, D s

private theorem measurable_run_mean {A : Type*} [MeasurableSpace A] (M : Model d)
    (n : ℕ) {w : A → Noise M.toSamplerData n} {s : A → ℝ}
    {f : A → Point d → ℝ} (hw : Measurable w) (hs : Measurable s)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a => liveMean M.toSamplerData n (w a) (completed n (s a)) (f a)) := by
  have hk : Measurable (fun a => completed n (s a)) := (measurable_const.mul hs).nat_floor
  have hl : Measurable (fun p : Noise M.toSamplerData n × ℕ =>
      live M.toSamplerData n p.1 p.2) :=
    measurable_from_prod_countable_left (fun k => measurable_live M.toSamplerData n k)
  unfold liveMean
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro i _
  exact hf.comp (measurable_id.prodMk ((measurable_pi_apply i).comp (hl.comp (hw.prodMk hk))))

/-- Joint measurability permits using the entire same run to select F. -/
theorem measurable_recordedResponseVariance (M : Model d) (H : ℝ) (n : ℕ)
    {F : Noise M.toSamplerData n → ℝ → Point d → ℝ}
    (hF : Measurable (Function.uncurry (Function.uncurry F))) :
    Measurable (fun ω => recordedResponseVariance M H n ω (F ω)) := by
  have h := measurable_run_mean M n measurable_fst measurable_snd hF
  have h2 := measurable_run_mean M n measurable_fst measurable_snd
    (f := fun (p : Noise M.toSamplerData n × ℝ) x => F p.1 p.2 x * F p.1 p.2 x) (hF.mul hF)
  have hv := h2.sub (h.mul h)
  exact (hv.comp (measurable_id.prodMk measurable_const)).add
    (hv.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo 0 H))).measurable

private theorem integrable_recorded_variance (M : Model d) (H : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) {F : ℝ → Point d → ℝ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ}
    (hb : ∀ s ∈ Ioo 0 H, ∀ x, |F s x| ≤ B) :
    IntegrableOn (fun s => recordedLiveVariance M n ω s (F s)) (Ioo 0 H) := by
  apply IntegrableOn.of_bound (by simp [Real.volume_Ioo])
    ((measurable_recordedLiveVariance_family M n hF).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable (B*B+B*B)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  change |recordedLiveVariance M n ω s (F s)| ≤ _
  unfold recordedLiveVariance testCov
  apply (abs_sub ..).trans
  refine add_le_add (abs_recordedLiveMean_le M n ω s (fun x => ?_)) ?_
  · rw [abs_mul]
    exact mul_self_le_mul_self (abs_nonneg _) (hb s hs x)
  · rw [abs_mul]
    exact mul_self_le_mul_self (abs_nonneg _) (abs_recordedLiveMean_le M n ω s (hb s hs))

private theorem recorded_oracle_measurable (M : Model d) (H : ℝ) :
    Measurable (Function.uncurry (fun s => curveEvidenceResponse M r s H)) :=
  measurable_curveEvidenceResponse_param M (a := fun _ => r)
    (Real.measurable_exp.comp measurable_snd.neg) measurable_fst measurable_const measurable_snd

private theorem recorded_error_eq (M : Model d) {H : ℝ} (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) (F : ℝ → Point d → ℝ) :
    recordedResponseError M H n ω F =
      let D := fun s => liveMean M.toSamplerData n ω (completed n s)
        (fun x => |F s x - curveEvidenceResponse M r s H x|)
      D 0 + ∫ s in Ioo 0 H, D s := by
  dsimp only [recordedResponseError]
  rw [curveEvidenceResponse_r M le_rfl hH]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by
    rw [curveEvidenceResponse_r M hs.1.le hs.2.le]

theorem measurable_recordedResponseError (M : Model d) {H : ℝ} (hH : 0 ≤ H) (n : ℕ)
    {F : Noise M.toSamplerData n → ℝ → Point d → ℝ}
    (hF : Measurable (Function.uncurry (Function.uncurry F))) :
    Measurable (fun ω => recordedResponseError M H n ω (F ω)) := by
  have hg := recorded_oracle_measurable M H
  have hm : Measurable (Function.uncurry (fun (p : Noise M.toSamplerData n × ℝ) x =>
      |F p.1 p.2 x - curveEvidenceResponse M r p.2 H x|)) :=
    continuous_abs.measurable.comp (hF.sub
      (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hd := measurable_run_mean M n measurable_fst measurable_snd hm
  simp only [recorded_error_eq M hH]
  exact (hd.comp (measurable_id.prodMk measurable_const)).add
    (hd.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo 0 H))).measurable

/-- The deterministic substitution estimate for the full recorded statistic.
The response can depend arbitrarily on this run. Only measurability in time
and space for this particular realization is needed here. -/
theorem recordedResponseVariance_sub_oracle_le (M : Model d) {H B : ℝ}
    (hH : 0 ≤ H) (hB : 1+H ≤ B) (n : ℕ) (ω : Noise M.toSamplerData n)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F))
    (hb : ∀ s ∈ Icc 0 H, ∀ x, |F s x| ≤ B) :
    |recordedResponseVariance M H n ω F - recordedOracleEvidenceVariance M H n ω| ≤
      4*B*recordedResponseError M H n ω F := by
  let G := fun s => curveEvidenceResponse M r s H
  let D := fun s => liveMean M.toSamplerData n ω (completed n s) (fun x => |F s x - G s x|)
  have hg (s) (hs : s ∈ Icc 0 H) (x) : |G s x| ≤ B :=
    (abs_curveEvidenceResponse_le M hs.1 hs.2 x).trans hB
  have hm : Measurable (Function.uncurry G) := recorded_oracle_measurable M H
  have ho : recordedOracleEvidenceVariance M H n ω = recordedResponseVariance M H n ω G := by
    unfold recordedOracleEvidenceVariance recordedResponseVariance recordedBirthVariance G
    rw [curveEvidenceResponse_r M le_rfl hH]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by
      rw [curveEvidenceResponse_r M hs.1.le hs.2.le]
  have hd : Measurable D := measurable_run_mean M n (w := fun _ => ω) (s := id)
    (f := fun s x => |F s x - G s x|) measurable_const measurable_id
    (continuous_abs.measurable.comp (hF.sub hm))
  have hi : IntegrableOn D (Ioo 0 H) := by
    apply IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hd.aestronglyMeasurable (B+B)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact abs_recordedLiveMean_le M n ω s (f := fun x => |F s x - G s x|) fun x =>
      (abs_abs _).trans_le ((abs_sub ..).trans (add_le_add (hb s (Ioo_subset_Icc_self hs) x)
        (hg s (Ioo_subset_Icc_self hs) x)))
  have hiF := integrable_recorded_variance M H n ω hF (fun s hs => hb s (Ioo_subset_Icc_self hs))
  have hiG := integrable_recorded_variance M H n ω hm (fun s hs => hg s (Ioo_subset_Icc_self hs))
  rw [ho, recorded_error_eq M hH]
  change |recordedResponseVariance M H n ω F - recordedResponseVariance M H n ω G| ≤
    4*B*(D 0 + ∫ s in Ioo 0 H, D s)
  unfold recordedResponseVariance recordedBirthVariance
  rw [add_sub_add_comm, mul_add, ← integral_sub hiF hiG, ← integral_const_mul]
  refine (abs_add_le ..).trans (add_le_add
    (abs_recordedLiveVariance_sub_le M n ω 0 (hb _ ⟨le_rfl,hH⟩) (hg _ ⟨le_rfl,hH⟩)) ?_)
  refine abs_integral_le_integral_abs.trans (integral_mono_ae (hiF.sub hiG).abs
    (hi.const_mul _) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact abs_recordedLiveVariance_sub_le M n ω s (hb _ (Ioo_subset_Icc_self hs))
    (hg _ (Ioo_subset_Icc_self hs))

/-- A same-run fit is sufficient if its empirical error budget tends to zero
in probability. The hypothesis concerns the realized clouds used to compute the estimate. A fresh
prior draw would give a different error criterion. -/
theorem recordedResponseVariance_consistent_of_error {m l : ℕ} (M : Model d) (tests : Tests M m l)
    {H B : ℝ} (hH : 0 ≤ H) (hB : 1+H ≤ B)
    {F : (n : ℕ) → Noise M.toSamplerData n → ℝ → Point d → ℝ}
    (hF : ∀ n, Measurable (Function.uncurry (Function.uncurry (F n))))
    (hb : ∀ n ω, ∀ s ∈ Icc 0 H, ∀ x, |F n ω s x| ≤ B)
    (herr : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | δ ≤ recordedResponseError M H n ω (F n ω)}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |recordedResponseVariance M H n ω (F n ω) -
        limitCov M tests H .evidence H .evidence|}) atTop (𝓝 0) := by
  have hc : 0 < 4*B := by linarith
  have hl := (herr (ε/2/(4*B)) (div_pos (half_pos hε) hc)).add
    (recordedOracleEvidenceVariance_consistent M tests hH _ (half_pos hε))
  rw [add_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
  intro n
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  have hm : Measurable (Function.uncurry (F n ω)) :=
    (hF n).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have he := recordedResponseVariance_sub_oracle_le M hH hB n ω hm (hb n ω)
  by_contra h
  have hx : recordedResponseError M H n ω (F n ω) < ε/2/(4*B) :=
    lt_of_not_ge (fun h' => h (Or.inl h'))
  have hy : |recordedOracleEvidenceVariance M H n ω - limitCov M tests H .evidence H .evidence| <
      ε/2 := lt_of_not_ge (fun h' => h (Or.inr h'))
  exact (not_lt_of_ge hω) ((abs_sub_le _ (recordedOracleEvidenceVariance M H n ω) _).trans_lt
    ((add_lt_add (he.trans_lt ((lt_div_iff₀' hc).mp hx)) hy).trans_eq (add_halves ε)))

end NestedSampling
