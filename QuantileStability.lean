module

public import CutoffDynamics
public import RecordTightness
public import MassCDFStability

/-! # Stability of the current empirical mass quantile, including tied records -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

/-- Domination by the prior gives a lower slope of one for closed mass CDFs on the entire
unit interval. -/
theorem sub_le_massCDF_sub (M : Model d) {ν : Measure (Point d)} [IsFiniteMeasure ν]
    (hdom : M.prior ≤ ν) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    v - u ≤ ν.real {x | M.mass x ≤ v} - ν.real {x | M.mass x ≤ u} := by
  let s := M.mass ⁻¹' Ioc u v
  have hsub : Ioc u v ⊆ Ioc 0 1 := fun x hx => ⟨hu.trans_lt hx.1, hx.2.trans hv⟩
  have hπ : M.prior.real s = v-u := by
    change M.prior.real (M.mass ⁻¹' Ioc u v) = _
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Ioc, M.map_mass,
      restrict_Ioo_eq_restrict_Ioc, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hsub, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  have hs : s = {x | M.mass x ≤ v} \ {x | M.mass x ≤ u} :=
    Set.ext fun x => ⟨fun h => ⟨h.2, h.1.not_ge⟩, fun h => ⟨lt_of_not_ge h.2, h.1⟩⟩
  rw [← hπ, ← measureReal_sdiff (show {x | M.mass x ≤ u} ⊆ {x | M.mass x ≤ v} from
    fun x hx => hx.trans huv) (measurableSet_le M.measurable_mass measurable_const), ← hs]
  exact ENNReal.toReal_mono (measure_ne_top ν s) (hdom s)

private theorem currentMass_mem_Icc (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    currentMass M n ω k ∈ Icc 0 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Label n))
    (fun j => M.mass (live M.toSamplerData n ω k j))
  change currentMass M n ω k = _ at hi
  rw [hi]
  exact ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩

/-- A rank-one quantile is stable to the closed CDF error alone, including quantiles at either endpoint. -/
theorem abs_sub_unitQuantile_le (M : Model d) {ν : Measure (Point d)} [IsFiniteMeasure ν]
    (hdom : M.prior ≤ ν) {q b ε : ℝ} (hq : q ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hunit : ν.real {x | M.mass x ≤ q} = 1) {G : ℝ → ℝ}
    (hrank : ∀ u ∈ Icc (0 : ℝ) 1, 1 ≤ G u ↔ b ≤ u)
    (herr : ∀ u ∈ Icc (0 : ℝ) 1, |G u - ν.real {x | M.mass x ≤ u}| ≤ ε) :
    |b - q| ≤ ε := by
  have he := (abs_nonneg _).trans (herr b hb)
  rw [abs_le]
  constructor
  · by_cases h : b ≤ q
    · have hs := sub_le_massCDF_sub M hdom hb.1 h hq.2
      have hb1 := (hrank b hb).mpr le_rfl
      have hδ := (abs_le.mp (herr b hb)).2
      linarith
    · linarith [lt_of_not_ge h]
  · by_contra! h
    obtain ⟨u, hqu, hub⟩ := exists_between (show q+ε < b by linarith)
    have hu : u ∈ Icc 0 1 := ⟨by linarith [hq.1], hub.le.trans hb.2⟩
    have hs := sub_le_massCDF_sub M hdom hq.1 (show q ≤ u by linarith) hu.2
    have hlt : G u < 1 := lt_of_not_ge (fun h₁ => hub.not_ge ((hrank u hu).mp h₁))
    have hδ := (abs_le.mp (herr u hu)).1
    linarith

/-- At a completed event the cutoff obeys the sharp uniform closed-CDF error bound. -/
theorem currentMass_sub_quantile_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    {ν : Measure (Point d)} [IsFiniteMeasure ν] (hdom : M.prior ≤ ν)
    {q ε : ℝ} (hq : q ∈ Icc 0 1) (hunit : ν.real {x | M.mass x ≤ q} = 1)
    (herr : ∀ u ∈ Icc (0 : ℝ) 1,
      |recordMean M n ω k (fun x => if M.mass x ≤ u then 1 else 0) - ν.real {x | M.mass x ≤ u}| ≤ ε) :
    |currentMass M n ω k - q| ≤ ε :=
  abs_sub_unitQuantile_le M hdom hq (currentMass_mem_Icc M n ω k) hunit
    (fun u _ => one_le_recordMean_closedCut_iff M n ω k u) herr

/-- Below the current cutoff at least one live label is absent, and no deletion is counted.
The gap to unit mass is at least the weight of a full label. -/
theorem recordMean_closedCut_le_one_sub_inv (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) {u : ℝ} (hu : u < currentMass M n ω k) :
    recordMean M n ω k (fun x => if M.mass x ≤ u then 1 else 0) ≤ 1 - (population n)⁻¹ := by
  classical
  let f := fun x : Point d => if M.mass x ≤ u then (1:ℝ) else 0
  let X := live M.toSamplerData n ω k
  have hz (j : ℕ) (hj : j ∈ Finset.range k) : f (deleted M.toSamplerData n ω (j+1)) = 0 :=
    ite_eq_right (hu.trans_le (currentMass_le_mass_deleted M n ω (Finset.mem_range.mp hj))).not_ge
  change recordMean M n ω k f ≤ _
  rw [recordMean_eq_liveMean_add_deleted, Finset.sum_eq_zero hz, zero_div, add_zero]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Label n))
    (fun i => M.mass (X i))
  have hfi : f (X i) = 0 := ite_eq_right (show u < M.mass (X i) from hi ▸ hu).not_ge
  have hsum : ∑ j : Label n, f (X j) ≤ (n+1 : ℝ) := by
    rw [Fin.sum_univ_succAbove (fun i => f (X i)) i, hfi, zero_add]
    calc
      _ ≤ ∑ _ : Fin (n+1), (1:ℝ) := Finset.sum_le_sum fun j _ => by dsimp [f]; split <;> norm_num
      _ = _ := by simp
  change (∑ j : Label n, f (X j)) / population n ≤ _
  rw [div_le_iff₀ (by unfold population; positivity)]
  simpa [sub_mul, population, show (n+2 : ℝ) ≠ 0 by positivity] using
    (show ∑ j : Label n, f (X j) ≤ (n+2 : ℝ)-1 by linarith)

/-- A partial birth has strictly less than one full label's weight. Thus every
interpolated record measure has the same unit quantile as the completed cloud. -/
theorem one_le_recordAt_closedCut_iff (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    1 ≤ recordAt M n ω t (fun x => if M.mass x ≤ u then 1 else 0) ↔ currentMass M n ω (completed n t) ≤ u := by
  let N := population n
  let k := completed n t
  let θ := N*t-k
  let f := fun x : Point d => if M.mass x ≤ u then (1:ℝ) else 0
  let y := birth M.toSamplerData n ω (k+1)
  have hN : 0 < N := by dsimp [N, population]; positivity
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have hθ' : θ < 1 := Nat.self_sub_floor_lt_one _
  have hfy : f y ∈ Icc (0:ℝ) 1 := by dsimp [f]; split <;> norm_num
  change (1 ≤ if θ = 0 then recordMean M n ω k f else recordMean M n ω k f + θ * f y / N) ↔ _
  split_ifs with hzero
  · exact one_le_recordMean_closedCut_iff M n ω k u
  · constructor
    · intro h
      by_contra! hlt
      have hrec := recordMean_closedCut_le_one_sub_inv M n ω k hlt
      change recordMean M n ω k f ≤ 1-N⁻¹ at hrec
      have hpart : θ * f y / N < N⁻¹ := by
        rw [← one_div, div_lt_div_iff_of_pos_right hN]
        exact (mul_le_of_le_one_right hθ hfy.2).trans_lt hθ'
      linarith
    · intro hcut
      exact ((one_le_recordMean_closedCut_iff M n ω k u).mpr hcut).trans
        (le_add_of_nonneg_right (div_nonneg (mul_nonneg hθ hfy.1) hN.le))

/-- The sharp cutoff estimate also applies to interpolated physical record measures. -/
theorem currentMass_sub_quantile_le_of_recordMeasureAt (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {ν : Measure (Point d)} [IsFiniteMeasure ν] (hdom : M.prior ≤ ν)
    {q ε : ℝ} (hq : q ∈ Icc 0 1) (hunit : ν.real {x | M.mass x ≤ q} = 1)
    (herr : ∀ u ∈ Icc (0 : ℝ) 1,
      |(recordMeasureAt M n ω t {x | M.mass x ≤ u} : ℝ) - ν.real {x | M.mass x ≤ u}| ≤ ε) :
    |currentMass M n ω (completed n t) - q| ≤ ε := by
  apply abs_sub_unitQuantile_le M hdom hq (currentMass_mem_Icc M n ω _) hunit _ herr
  intro u _
  rw [recordMeasureAt_apply M n ω ht]
  exact one_le_recordAt_closedCut_iff M n ω ht u

/-- Strict and closed versions of the candidate unit quantile agree at every diffuse mass level. -/
theorem strict_massCDF_eq_closed_of_null (M : Model d) (ν : Measure (Point d)) (u : ℝ)
    (hz : ν {x | M.mass x = u} = 0) :
    ν.real {x | M.mass x < u} = ν.real {x | M.mass x ≤ u} := by
  have hs : {x | M.mass x ≤ u} \ {x | M.mass x < u} = {x | M.mass x = u} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    exact le_antisymm_iff.symm
  apply congrArg ENNReal.toReal
  exact measure_eq_measure_of_null_sdiff (fun x (hx : M.mass x < u) => hx.le) (hs ▸ hz)

/-- The maximum mass carried at one level is bounded by twice the uniform closed-CDF
error against a candidate diffuse at that level. This applies to any finite approximant,
including the actual interpolated record measures. -/
theorem mass_level_le_two_mul_closedCDF_error (M : Model d) (ρ ν : FiniteMeasure (Point d))
    {u ε : ℝ} (hu : u ∈ Icc 0 1) (hz : (ν : Measure (Point d)) {x | M.mass x = u} = 0)
    (herr : ∀ a ∈ Icc (0 : ℝ) 1,
      |(ρ {x | M.mass x ≤ a} : ℝ) - (ν {x | M.mass x ≤ a} : ℝ)| ≤ ε) :
    (ρ {x | M.mass x = u} : ℝ) ≤ 2 * ε := by
  let F := fun v : ℝ => (ν {x | M.mass x ≤ v} : ℝ)
  let G := fun v : ℝ => (ρ {x | M.mass x ≤ v} : ℝ)
  let L := (ρ {x | M.mass x < u} : ℝ)
  have hε := (abs_nonneg _).trans (herr u hu)
  have hb : F u ≤ L + ε := by
    rcases eq_or_ne ν 0 with rfl | hν
    · have hL : 0 ≤ L := NNReal.coe_nonneg _
      simpa [F] using add_nonneg hL hε
    rcases hu.1.eq_or_lt with h | h
    · have hs : {x | M.mass x ≤ u} = {x | M.mass x = u} := by
        ext x
        exact ⟨fun hx => le_antisymm hx (h ▸ ENNReal.toReal_nonneg), fun hx => hx.le⟩
      have hzero : ν {x | M.mass x = u} = 0 := (ν.null_iff_toMeasure_null _).mpr hz
      change (ν {x | M.mass x ≤ u} : ℝ) ≤ L + ε
      rw [hs, hzero, NNReal.coe_zero]
      exact add_nonneg (NNReal.coe_nonneg _) hε
    · have ht : Tendsto F (𝓝[<] u) (𝓝 (F u)) :=
        (tendsto_mass_sublevels M (μ := fun _ : ℝ => ν) (a := id) tendsto_const_nhds
          (show Tendsto id (𝓝[<] u) (𝓝 u) from nhdsWithin_le_nhds) hν hz).1
      apply le_of_tendsto ht
      filter_upwards [Ioo_mem_nhdsLT h] with v hv
      have hδ := (abs_le.mp (herr v ⟨hv.1.le, hv.2.le.trans hu.2⟩)).1
      have hGL : G v ≤ L := NNReal.coe_le_coe.mpr (ρ.apply_mono (fun x hx => lt_of_le_of_lt hx hv.2))
      change -ε ≤ G v - F v at hδ
      linarith
  have hsplit : (ρ {x | M.mass x = u} : ℝ) = G u - L := by
    change (ρ : Measure (Point d)).real _ = (ρ : Measure (Point d)).real _ - (ρ : Measure (Point d)).real _
    rw [← measureReal_sdiff (show {x | M.mass x < u} ⊆ {x | M.mass x ≤ u} from fun x (hx : M.mass x < u) => hx.le)
      (measurableSet_lt M.measurable_mass measurable_const)]
    congr 1
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    exact le_antisymm_iff
  have hc : G u - F u ≤ ε := (abs_le.mp (herr u hu)).2
  linarith

/-- Along a convergent sequence of actual record paths, current cutoffs converge
uniformly and the largest mass-level atom vanishes uniformly in time. -/
theorem tendstoUniformly_currentMass_and_level_atoms (M : Model d) {H : ℝ}
    (row : ℕ → ℕ) (ω : ∀ j, Noise M.toSamplerData (row j))
    {v : C(ClockInterval H, FiniteMeasure (Point d))}
    (hp : Tendsto (fun j => recordMeasurePath M (row j) (ω j) H) atTop (𝓝 v))
    (hdom : ∀ t, M.prior ≤ (v t : Measure (Point d)))
    (hz : ∀ t (a : Icc (0 : ℝ) 1), (v t : Measure (Point d)) {x | M.mass x = a} = 0)
    {q : ClockInterval H → Icc (0 : ℝ) 1}
    (hq : ∀ t, (v t : Measure (Point d)).real {x | M.mass x < q t} = 1) :
    TendstoUniformly (fun j (t : ClockInterval H) => currentMass M (row j) (ω j) (completed (row j) t))
      (fun t => (q t : ℝ)) atTop ∧
    TendstoUniformly (fun j (z : ClockInterval H × Icc (0 : ℝ) 1) =>
      (recordMeasureAt M (row j) (ω j) z.1 {x | M.mass x = z.2} : ℝ)) (fun _ => 0) atTop := by
  have hne (t : ClockInterval H) : v t ≠ 0 := by
    intro he
    have h := hq t
    rw [he] at h
    simp at h
  have hc := Metric.tendstoUniformly_iff.mp (tendstoUniformly_record_massCDF M hp hne hz).1
  have hbound (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ j in atTop, ∀ (t : ClockInterval H) (a : Icc (0 : ℝ) 1),
      |(recordMeasureAt M (row j) (ω j) t {x | M.mass x ≤ a} : ℝ) -
        (v t {x | M.mass x ≤ a} : ℝ)| ≤ δ := by
    filter_upwards [hc δ hδ] with j hj
    intro t a
    rw [abs_sub_comm]
    exact (hj (t,a)).le
  constructor
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hbound (ε / 2) (half_pos hε)] with j hj
    intro t
    rw [dist_comm, Real.dist_eq]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply currentMass_sub_quantile_le_of_recordMeasureAt M _ _ t.2.1 (hdom t) (q t).2
    · rw [← strict_massCDF_eq_closed_of_null M _ _ (hz t (q t))]
      exact hq t
    · exact fun a ha => hj t ⟨a, ha⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hbound (ε / 4) (by positivity)] with j hj
    rintro ⟨t, a⟩
    rw [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact (mass_level_le_two_mul_closedCDF_error M _ _ a.2 (hz t a)
      (fun b hb => hj t ⟨b, hb⟩)).trans_lt (by linarith)

end NestedSampling
