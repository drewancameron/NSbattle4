module

public import FixedGridTimeModulus

/-! # Tightness of continuous polygons from the asymptotic modulus (G5.31–32) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace NestedSampling
namespace PathTightness
variable {H : ℝ}

private theorem finite_steps (hH : 0 ≤ H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ f : C(ClockInterval H, ℝ), timeModulus f δ ≤ 1 →
      ∀ t, dist (f ⟨0,le_rfl,hH⟩) (f t) ≤ N := by
  have hp := half_pos hδ
  obtain ⟨N,hN⟩ := exists_nat_gt (H / (δ/2))
  refine ⟨N, ?_⟩
  intro f hf t
  let u (j : ℕ) : ClockInterval H := ⟨min (t:ℝ) (j*(δ/2)), le_min t.2.1 (by positivity),
    (min_le_left _ _).trans t.2.2⟩
  have hu : u 0 = ⟨0,le_rfl,hH⟩ := by ext; simp [u,t.2.1]
  have hv : u N = t :=
    Subtype.ext (min_eq_left (t.2.2.trans ((div_lt_iff₀ hp).mp hN).le))
  have hi (j : ℕ) : dist (u j) (u (j+1)) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    simp only [u, Nat.cast_add, Nat.cast_one, min_def]
    split_ifs <;> constructor <;> linarith
  have h := dist_le_range_sum_of_dist_le (f := fun j => f (u j)) N
    (d := fun _ => (1:ℝ)) (fun {j} _ =>
      (dist_le_timeModulus (continuousPath_bounded f) (hi j)).trans hf)
  simpa only [hu,hv,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using h

def family (hH : 0 ≤ H) (K : Set ℝ) (δ : ℕ → ℝ) : Set C(ClockInterval H, ℝ) :=
  {f | f ⟨0,le_rfl,hH⟩ ∈ K ∧ ∀ j : ℕ, timeModulus f (δ j) ≤ 1 / 2^j}

theorem compact_family (hH : 0 ≤ H) {K : Set ℝ} (hK : IsCompact K) {δ : ℕ → ℝ}
    (hδ : ∀ j, 0 < δ j) : IsCompact (closure (family hH K δ)) := by
  have : T2Space (UniformOnFun (ClockInterval H) ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun f : C(ClockInterval H, ℝ) => fun t => f t)
    (𝔖 := {K | IsCompact K}) (fun _ h => h)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding ?_ ?_
  · intro _ _
    apply Equicontinuous.equicontinuousOn
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have h : Tendsto (fun j : ℕ => (1:ℝ) / 2^j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨j,hj⟩ := (h.eventually (gt_mem_nhds hε)).exists
    exact ⟨δ j, hδ j, fun s hs f =>
      (dist_le_timeModulus (continuousPath_bounded f.val) ((dist_comm t s).trans_lt hs)).trans_lt
        ((f.property.2 j).trans_lt hj)⟩
  · intro _ _ t _
    obtain ⟨N,hN⟩ := finite_steps hH (hδ 0)
    obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℝ)
    refine ⟨Metric.closedBall (0:ℝ) (N + R), isCompact_closedBall _ _, ?_⟩
    intro f hf
    refine (dist_triangle (f t) (f ⟨0,le_rfl,hH⟩) 0).trans
      (add_le_add ?_ (hR hf.1))
    rw [dist_comm]
    exact hN f (by simpa using hf.2 0) t


variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  (X : ∀ n, Ω n → C(ClockInterval H, ℝ)) (hm : ∀ n, Measurable (X n))

include hm in
/-- Shrink a radius that works eventually to one valid for the finitely many
earlier continuous-path laws as well. -/
theorem uniform_radius {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η)
    {r : ℝ} (hr : 0 < r) (ht : ∀ᶠ n in atTop, μ n {ω | ε < timeModulus (X n ω) r} ≤ η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, μ n {ω | ε < timeModulus (X n ω) δ} ≤ η := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  have hsmall (i : Fin N) : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      μ i {ω | ε < timeModulus (X i ω) δ} ≤ η := by
    have hs : IsTightMeasureSet {((μ i).map (X i))} := isTightMeasureSet_singleton
    obtain ⟨K,hK,hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hs η hη
    have h := hp _ (mem_singleton _)
    rw [Measure.map_apply (hm i) hK.isClosed.measurableSet.compl] at h
    filter_upwards [compact_timeModulus hK hε] with δ hδ
    exact (measure_mono (show {ω | ε < timeModulus (X i ω) δ} ⊆ X i ⁻¹' Kᶜ from
      fun ω hω hk => not_lt_of_ge (hδ _ hk) hω)).trans h
  obtain ⟨δ,hd,hdr,hsmall'⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioi 0)
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)).and
      (eventually_all.mpr hsmall))).exists
  refine ⟨δ,hd,fun n => ?_⟩
  by_cases hn : n < N
  · exact hsmall' ⟨n,hn⟩
  refine (measure_mono ?_).trans (hN n (le_of_not_gt hn))
  intro ω hω
  exact lt_of_lt_of_le hω (timeModulus_le (timeModulus_nonneg (continuousPath_bounded _) _)
    fun s t hst => dist_le_timeModulus (continuousPath_bounded _) (hst.trans hdr))

end PathTightness

/-- G5.31–32. Tight values at zero and asymptotic control of each strict
modulus in probability give tightness of the entire sequence in uniform topology. -/
theorem isTightMeasureSet_of_asymptotic_timeModulus (hH : 0 ≤ H)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → C(ClockInterval H, ℝ)) (hm : ∀ n, Measurable (X n))
    (h0 : IsTightMeasureSet (range fun n =>
      (μ n).map fun ω => X n ω ⟨0,le_rfl,hH⟩))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ε < timeModulus (X n ω) δ} ≤ η) :
    IsTightMeasureSet (range fun n => (μ n).map (X n)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro η hη
  have hη' := ENNReal.half_pos hη.ne'
  obtain ⟨K,hK,hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h0 _ hη'
  obtain ⟨e,he,hsum⟩ := ENNReal.exists_pos_sum_of_countable' hη'.ne' ℕ
  have hex (j : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ n,
      μ n {ω | 1 / 2^j < timeModulus (X n ω) δ} ≤ e j := by
    obtain ⟨r,hr,ht⟩ := hw (1/2^j) (by positivity) _ (he j)
    exact PathTightness.uniform_radius μ X hm (by positivity) (he j) hr ht
  choose δ hδ htail using hex
  have hc := PathTightness.compact_family hH hK hδ
  refine ⟨_,hc,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [Measure.map_apply (hm n) hc.isClosed.measurableSet.compl]
  have hi := hp _ (mem_range_self n)
  rw [Measure.map_apply (show Measurable (fun ω => X n ω ⟨0,le_rfl,hH⟩) from
    (ContinuousMap.measurable_eval _).comp (hm n))
    hK.isClosed.measurableSet.compl] at hi
  let S (j : ℕ) := {ω | 1 / 2^j < timeModulus (X n ω) (δ j)}
  have hs : μ n (⋃ j, S j) ≤ η/2 :=
    (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (fun j => htail j n)).trans hsum.le)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hi hs).trans_eq (ENNReal.add_halves η)))
  intro ω hω
  by_contra h
  apply hω
  refine subset_closure ⟨by exact not_not.mp (fun hh => h (Or.inl hh)), ?_⟩
  intro j
  exact le_of_not_gt fun hj => h (Or.inr (mem_iUnion.mpr ⟨j,hj⟩))



/-- The G5.31 tightness criterion using the asymptotic L² modulus directly. -/
theorem isTightMeasureSet_of_asymptotic_timeModulus_lpNorm (hH : 0 ≤ H)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → C(ClockInterval H, ℝ)) (hm : ∀ n, Measurable (X n))
    (h0 : IsTightMeasureSet (range fun n =>
      (μ n).map fun ω => X n ω ⟨0,le_rfl,hH⟩))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let Y := fun ω => timeModulus (X n ω) δ
      MemLp Y 2 (μ n) ∧ lpNorm Y 2 (μ n) ≤ ε) :
    IsTightMeasureSet (range fun n => (μ n).map (X n)) := by
  refine isTightMeasureSet_of_asymptotic_timeModulus hH μ X hm h0 ?_
  intro ε hε η hη
  obtain ⟨r,hr,hpos,hrη⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  obtain ⟨δ,hd,hδ⟩ := (Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioi 0)
    (hw (ε * Real.sqrt r) (mul_pos hε (Real.sqrt_pos.mpr (ENNReal.ofReal_pos.mp hpos))))).exists
  refine ⟨δ,hd,?_⟩
  filter_upwards [hδ] with n hn
  let Y := fun ω => timeModulus (X n ω) δ
  have hY : Measurable Y := (continuous_timeModulus δ).measurable.comp (hm n)
  have hsub : {ω | ε < Y ω} ⊆ {ω | ε^2 ≤ Y ω ^ 2} :=
    fun _ h => pow_le_pow_left₀ hε.le (le_of_lt h) 2
  refine (measure_mono hsub).trans (le_trans ?_ hrη.le)
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_mul_le_mul_left _ (show 0 < ε^2 by positivity)
  refine (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sq_nonneg (Y ω)) hn.1.integrable_sq _).trans ?_
  rw [← lpNorm_two_sq_eq_integral_sq _ hY]
  exact (pow_le_pow_left₀ lpNorm_nonneg hn.2 2).trans_eq (by rw [mul_pow,Real.sq_sqrt hr])

end NestedSampling

