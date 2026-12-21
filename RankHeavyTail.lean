module

public import RankKernels

/-! # Record CLT for a prior with infinite second moment

On the nonnegative half-line the Lomax prior of shape and scale one has
survival function 1/(1+b). Its likelihood 1/(1+x) makes the likelihood rank
a measurable coordinate. Every ordered list of reversible proposal kernels
is allowed. The record observables remain bounded and Borel measurable. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling.RankPresentation.HeavyTail

abbrev State := Ici (0 : ℝ)

/-- Quantile a/(1-a) on the attainable ranks. Values elsewhere ensure a
total measurable function into the half-line. -/
def quantile (a : ℝ) : State := ⟨max 0 (a / (1-a)),le_max_left _ _⟩

theorem measurable_quantile : Measurable quantile :=
  (measurable_const.max (measurable_id.div (measurable_const.sub measurable_id))).subtype_mk

theorem quantile_val {a : ℝ} (ha : a ∈ Ico (0:ℝ) 1) :
    (quantile a : ℝ) = a / (1-a) :=
  max_eq_right (div_nonneg ha.1 (sub_nonneg.mpr ha.2.le))

theorem rank_mem {b : ℝ} (hb : 0 ≤ b) : b / (1+b) ∈ Ico (0:ℝ) 1 :=
  ⟨by positivity, (div_lt_one (by positivity : 0 < 1+b)).mpr (by linarith)⟩

theorem one_sub_rank {b : ℝ} (hb : 0 ≤ b) : 1 - b / (1+b) = 1 / (1+b) := by
  field_simp
  ring

theorem surjOn_quantile : SurjOn quantile (Ico (0:ℝ) 1) univ := by
  intro y _
  have hy : 0 ≤ (y:ℝ) := y.2
  refine ⟨_,rank_mem hy,Subtype.ext ?_⟩
  rw [quantile_val (rank_mem hy),one_sub_rank hy]
  field_simp

def likelihood (x : State) : ℝ := 1 / (1+(x:ℝ))

theorem measurable_likelihood : Measurable likelihood :=
  measurable_const.div (measurable_const.add measurable_subtype_coe)

theorem likelihood_nonneg (x : State) : 0 ≤ likelihood x :=
  div_nonneg zero_le_one (add_nonneg zero_le_one x.2)

theorem likelihood_quantile {a : ℝ} (ha : a ∈ Ico (0:ℝ) 1) :
    likelihood (quantile a) = 1-a := by
  have h : 0 < 1-a := sub_pos.mpr ha.2
  rw [likelihood,quantile_val ha]
  have he : 1 + a / (1-a) = 1 / (1-a) := by field_simp; ring
  rw [he,one_div,one_div,inv_inv]

theorem likelihood_order : StrictAntiOn (likelihood ∘ quantile) (Ico (0:ℝ) 1) := by
  intro a ha b hb hab
  simp only [Function.comp_apply,likelihood_quantile ha,likelihood_quantile hb]
  linarith

def prior : Measure State := (volume.restrict (Ioo (0:ℝ) 1)).map quantile

instance : IsProbabilityMeasure prior := by
  constructor
  rw [prior,Measure.map_apply measurable_quantile MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,Real.volume_Ioo]
  norm_num

/-- Exact tail at every nonnegative threshold, including zero. -/
theorem prior_tail {b : ℝ} (hb : 0 ≤ b) :
    prior.real {x | b < (x:ℝ)} = 1 / (1+b) := by
  have hm : MeasurableSet {x : State | b < (x:ℝ)} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  have hpre : (quantile ⁻¹' {x | b < (x:ℝ)}) ∩ Ioo 0 1 = Ioo (b / (1+b)) 1 := by
    ext a
    have hiff (ha : a ∈ Ioo (0:ℝ) 1) : b < (quantile a:ℝ) ↔ b / (1+b) < a := by
      rw [quantile_val (Ioo_subset_Ico_self ha),lt_div_iff₀ (sub_pos.mpr ha.2),
        div_lt_iff₀ (by positivity : 0 < 1+b)]
      constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨h,ha⟩
      exact ⟨(hiff ha).mp h,ha.2⟩
    · intro h
      have ha : a ∈ Ioo (0:ℝ) 1 := ⟨(rank_mem hb).1.trans_lt h.1,h.2⟩
      exact ⟨(hiff ha).mpr h.1,ha⟩
  rw [prior,map_measureReal_apply measurable_quantile hm,
    measureReal_restrict_apply (hm.preimage measurable_quantile),hpre,
    Real.volume_real_Ioo_of_le (rank_mem hb).2.le,one_sub_rank hb]

/-- If the second moment were a finite number C, the tail at b = C+1
would already force b²/(1+b) ≤ C, a contradiction. -/
theorem not_integrable_sq : ¬ Integrable (fun x : State => (x:ℝ)^2) prior := by
  intro hi
  let C := ∫ x : State, (x:ℝ)^2 ∂prior
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  let b := C + 1
  have hb : 0 ≤ b := by unfold b; positivity
  let A := {x : State | b < (x:ℝ)}
  have hm : MeasurableSet A := measurableSet_lt measurable_const measurable_subtype_coe
  have hle : ∀ x : State, A.indicator (fun _ => b^2) x ≤ (x:ℝ)^2 := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact pow_le_pow_left₀ hb (le_of_lt hx) _
    · rw [indicator_of_notMem hx]
      exact sq_nonneg _
  have hbound : b^2 / (1+b) ≤ C := by
    have h := integral_mono ((integrable_const _).indicator hm) hi hle
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,prior_tail hb] at h
    simpa [C,div_eq_mul_inv,mul_comm] using h
  have h := (div_le_iff₀ (by positivity : 0 < 1+b)).mp hbound
  unfold b at h
  nlinarith

theorem not_memLp_two : ¬ MemLp (fun x : State => (x:ℝ)) 2 prior :=
  fun h => not_integrable_sq h.integrable_sq

/-- For every finite schedule of prior-reversible target moves the same
presentation gives the joint record path CLT on every fixed horizon. -/
theorem record_clt {d : ℕ} (M : Model d) (K : Fin M.T → Kernel State State)
    (hK : ∀ i, IsMarkovKernel (K i)) (hrev : ∀ i, (K i).IsReversible prior) :
    ∃ (S : RefreshSchedule M) (P : RankPresentation S State),
      P.encode = quantile ∘ M.mass ∧ P.Realizes prior likelihood K ∧
      S.Reversible ∧ ∀ {H : ℝ} (hH : 0 ≤ H), P.TargetRecordCLT hH := by
  have : StandardBorelSpace State := measurableSet_Ici.standardBorel
  exact quantile_record_clt M quantile measurable_quantile surjOn_quantile
    likelihood measurable_likelihood likelihood_nonneg likelihood_order K hK hrev

end NestedSampling.RankPresentation.HeavyTail
