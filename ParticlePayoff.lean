module

public import ParticleFamilyTransfer
public import ParticleTotalMoments
public import RefreshEvidence
public import EvidenceCentre

/-! # T2. Strict stopping for a positive bounded Borel payoff

The first strict comparison uses the exact cumulative deletion widths and
the remaining live mean after replacement. The payoff need not be monotone
in rank. Its deterministic remaining integral is strictly decreasing since
each nonempty interval of ranks has positive prior mass.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d}

/-- The stopping payoff is positive at every state, with no positive
uniform lower bound required. -/
structure PositivePayoff (d : ℕ) where
  value : Point d → ℝ
  measurable : Measurable value
  pos : ∀ x, 0 < value x
  bound : ℝ
  bounded : ∀ x, |value x| ≤ bound

namespace PositivePayoff
variable (g : PositivePayoff d)

/-- In particular the actual model likelihood satisfies the hypotheses. -/
def likelihood (M : Model d) : PositivePayoff d where
  value := M.likelihood
  measurable := M.toSamplerData.likelihood_measurable
  pos := M.likelihood_pos
  bound := 1
  bounded x := by rw [abs_of_pos (M.likelihood_pos x)]; exact M.likelihood_le_one x

theorem bound_pos : 0 < g.bound :=
  (abs_pos.mpr (g.pos 0).ne').trans_le (g.bounded 0)

variable (M)

def mean : ℝ := ∫ x, g.value x ∂M.prior

def remainder (t : ℝ) : ℝ := r t * fluidLiveMean M t g.value

def gapCentre (δ t : ℝ) : ℝ := (1+δ) * g.remainder M t - δ * g.mean M

theorem integrable : Integrable g.value M.prior :=
  (integrable_const g.bound).mono' g.measurable.aestronglyMeasurable
    (ae_of_all _ fun x => g.bounded x)

theorem remainder_eq (t : ℝ) :
    g.remainder M t = ∫ x in M.mass ⁻¹' Iio (r t), g.value x ∂M.prior := by
  rw [remainder,fluidLiveMean,mul_div_cancel₀ _ (show r t ≠ 0 from (Real.exp_pos _).ne')]
  exact integral_indicator (M.measurable_mass measurableSet_Iio)

theorem remainder_zero : g.remainder M 0 = g.mean M := by
  simp [remainder,fluidLiveMean,r,cutTest,M.mass_lt_one,mean]

theorem remainder_strictAnti : StrictAntiOn (g.remainder M) (Ici 0) := by
  intro s hs t _ hst
  have hab : r t < r s := Real.exp_lt_exp.mpr (neg_lt_neg hst)
  have hb : r s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  rw [← sub_pos,g.remainder_eq M s,g.remainder_eq M t,
    ← setIntegral_sdiff (M.measurable_mass measurableSet_Iio) (g.integrable M).integrableOn
      (preimage_mono (Iio_subset_Iio hab.le)),← preimage_sdiff,Iio_sdiff_Iio,
    setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (g.pos x).le)
      (g.integrable M).integrableOn]
  have hu : Function.support g.value = univ := eq_univ_of_forall fun x => (g.pos x).ne'
  rw [hu,univ_inter,← Measure.map_apply M.measurable_mass measurableSet_Ico,M.map_mass,
    restrict_Ioo_eq_restrict_Icc,Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (show Ico (r t) (r s) ⊆ Icc 0 1 from fun _ hx =>
      ⟨(Real.exp_pos _).le.trans hx.1,hx.2.le.trans hb⟩),Real.volume_Ico]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

theorem gapCentre_strictAnti {δ : ℝ} (hδ : 0 < δ) : StrictAntiOn (g.gapCentre M δ) (Ici 0) := by
  intro s hs t ht hst
  simp only [gapCentre,sub_lt_sub_iff_right]
  exact mul_lt_mul_of_pos_left (g.remainder_strictAnti M hs ht hst) (by positivity)

theorem crossing {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ g.gapCentre M δ t = 0 ∧
      ∀ s : ℝ, 0 < s → g.gapCentre M δ s = 0 → s = t := by
  have hmean : 0 < g.mean M := by
    rw [mean,integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (g.pos x).le)
      (g.integrable M),show Function.support g.value = univ from eq_univ_of_forall fun x =>
        (g.pos x).ne',measure_univ]
    exact zero_lt_one
  have h0 : 0 < g.gapCentre M δ 0 := by
    rw [gapCentre,g.remainder_zero]
    linarith
  have hc : Continuous (g.gapCentre M δ) :=
    (continuous_const.mul ((show Continuous r from Real.continuous_exp.comp continuous_neg).mul
      (continuous_fluidLiveMean_borel M g.measurable g.bounded))).sub continuous_const
  have ht : Tendsto (g.remainder M) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun t => r t * g.bound) atTop (𝓝 0) by
      simpa [r] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const g.bound)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    rw [remainder,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < r t from Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_fluidLiveMean M h g.bounded) (Real.exp_pos _).le
  have hl : Tendsto (g.gapCentre M δ) atTop (𝓝 (-(δ*g.mean M))) := by
    unfold gapCentre
    simpa using (ht.const_mul (1+δ)).sub_const (δ*g.mean M)
  obtain ⟨t,ht,h⟩ := isPreconnected_Ici.intermediate_value_Ioc (a := (0:ℝ))
    (show (0:ℝ) ∈ Ici 0 from le_rfl) (le_principal_iff.mpr (Ici_mem_atTop 0))
    hc.continuousOn hl ⟨neg_neg_of_pos (mul_pos hδ hmean),h0.le⟩
  have hp : 0 < t := lt_of_le_of_ne ht (fun he => h0.ne (he.symm ▸ h.symm))
  exact ⟨t,hp,h,fun s hs h' => (g.gapCentre_strictAnti M hδ).injOn hs.le ht (h'.trans h.symm)⟩

variable {M} (S : RefreshSchedule M)

def dead (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, eventWeight n (j+1) * g.value (S.deleted n ω (j+1))

def live (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  remainingWeight n k * S.liveMean n ω k g.value

theorem stop_exists {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    ∃ k : ℕ, 1 ≤ k ∧ g.live S n ω k < δ * g.dead S n ω k := by
  have step k := mul_pos (eventWeight_succ_pos n k) (g.pos (S.deleted n ω (k+1)))
  have hd : Monotone (g.dead S n ω) := monotone_nat_of_le_succ fun k => by
    rw [dead,dead,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (step k).le
  have h1 : 0 < g.dead S n ω 1 := by simpa [dead] using step 0
  have hpos := div_pos (mul_pos hδ h1) g.bound_pos
  obtain ⟨j,hj⟩ := exists_nat_gt (-(Real.log (δ * g.dead S n ω 1 / g.bound) * (n+2:ℝ)))
  have hw : remainingWeight n (j+1) < δ * g.dead S n ω 1 / g.bound := by
    unfold remainingWeight
    conv_rhs => rw [← Real.exp_log hpos]
    apply Real.exp_lt_exp.mpr
    apply (div_lt_iff₀ (by positivity : 0 < (n+2:ℝ))).mpr
    push_cast
    linarith
  refine ⟨j+1,by omega,?_⟩
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_liveMean S g.bounded n ω (j+1)))
    (show 0 ≤ remainingWeight n (j+1) from (Real.exp_pos _).le)).trans_lt
      (((lt_div_iff₀ g.bound_pos).mp hw).trans_le
        (mul_le_mul_of_nonneg_left (hd (show 1 ≤ j+1 by omega)) hδ.le))

def index {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℕ := by
  classical
  exact Nat.find (g.stop_exists S hδ n ω)

theorem index_spec {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    1 ≤ g.index S hδ n ω ∧
      g.live S n ω (g.index S hδ n ω) < δ * g.dead S n ω (g.index S hδ n ω) := by
  classical
  exact Nat.find_spec (g.stop_exists S hδ n ω)

theorem index_le_iff {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    g.index S hδ n ω ≤ k ↔ ∃ j ∈ Icc 1 k, g.live S n ω j < δ * g.dead S n ω j := by
  classical
  constructor
  · intro h
    exact ⟨_,⟨(g.index_spec S hδ n ω).1,h⟩,(g.index_spec S hδ n ω).2⟩
  · rintro ⟨j,⟨hj,hjk⟩,hlt⟩
    exact (Nat.find_min' (g.stop_exists S hδ n ω) (m := j) ⟨hj,hlt⟩).trans hjk

theorem measurable_index {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : Measurable (g.index S hδ n) := by
  apply measurable_of_Iic
  intro k
  have he : (g.index S hδ n) ⁻¹' Iic k =
      ⋃ j ∈ Icc 1 k, {ω | g.live S n ω j < δ * g.dead S n ω j} := by
    ext ω
    simp only [mem_preimage,mem_Iic,g.index_le_iff,mem_iUnion,mem_ofPred_eq,exists_prop]
  rw [he]
  apply MeasurableSet.biUnion (Set.to_countable _)
  intro j _
  have hd : Measurable (fun ω => g.dead S n ω j) :=
    Finset.measurable_fun_sum _ fun i _ =>
      (g.measurable.comp (S.measurable_deleted n (i+1))).const_mul _
  exact measurableSet_lt ((measurable_scheduled_liveMean S g.measurable n j).const_mul
    (remainingWeight n j)) (hd.const_mul δ)

theorem likelihood_index {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    (likelihood M).index S hδ n ω = S.stopIndex n ω δ := by
  apply le_antisymm
  · exact ((likelihood M).index_le_iff S hδ n ω _).mpr ((S.stopIndex_le_iff n ω hδ _).mp le_rfl)
  · exact (S.stopIndex_le_iff n ω hδ _).mpr (((likelihood M).index_le_iff S hδ n ω _).mp le_rfl)

end PositivePayoff
end ParticleReview
