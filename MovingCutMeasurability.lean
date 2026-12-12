module

public import Challenge
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Time suprema and right limits at random strict-cut crossings -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

/-- A countable determining set for bounded paths with right continuity
below H. The assigned terminal value is sampled separately. -/
theorem measurable_supError_of_right {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH : 0 ≤ H) {e : Ω → ℝ → ℝ} (hm : ∀ t ∈ Icc 0 H, Measurable (fun ω => e ω t))
    (hr : ∀ ω t, t ∈ Ico 0 H → ContinuousWithinAt (e ω) (Ici t) t)
    (hb : ∀ ω, ∃ B : ℝ, ∀ t ∈ Icc 0 H, |e ω t| ≤ B) :
    Measurable (supError H e) := by
  let : Nonempty (ClockInterval H) := ⟨⟨H,hH,le_rfl⟩⟩
  let v (q : ℚ) : ClockInterval H :=
    if h : (q:ℝ) ∈ Ico 0 H then ⟨_,h.1,h.2.le⟩ else ⟨H,hH,le_rfl⟩
  have he : supError H e = fun ω => ⨆ q : ℚ, |e ω (v q)| := by
    funext ω
    obtain ⟨B,hB⟩ := hb ω
    have hq q : |e ω (v q)| ≤ ⨆ p : ℚ, |e ω (v p)| :=
      le_ciSup (f := fun p : ℚ => |e ω (v p)|) ⟨B,forall_mem_range.mpr fun p => hB _ (v p).2⟩ q
    apply le_antisymm
    · apply ciSup_le
      intro t
      rcases t.2.2.eq_or_lt with ht | ht
      · obtain ⟨q,hq'⟩ := exists_rat_gt H
        have hn : (q:ℝ) ∉ Ico 0 H := fun h => h.2.not_ge hq'.le
        simpa only [ht,v,dite_eq_right hn] using hq q
      · obtain ⟨u,_,hu,htend⟩ := Real.exists_seq_rat_strictAnti_tendsto t
        have hlim : Tendsto (fun n => (u n:ℝ)) atTop (𝓝[≥] t.val) :=
          tendsto_nhdsWithin_iff.mpr ⟨htend,Eventually.of_forall fun n => (hu n).le⟩
        apply le_of_tendsto ((hr ω t ⟨t.2.1,ht⟩).tendsto.comp hlim).abs
        filter_upwards [htend.eventually_lt_const ht] with n hn
        have hmem : (u n:ℝ) ∈ Ico 0 H := ⟨t.2.1.trans (hu n).le,hn⟩
        simpa only [Function.comp_apply,v,dite_eq_left hmem] using hq (u n)
    · exact ciSup_le fun q => le_ciSup (f := fun t : ClockInterval H => |e ω t|)
        ⟨B,forall_mem_range.mpr fun t => hB _ t.2⟩ (v q)
  rw [he]
  exact Measurable.iSup fun q => continuous_abs.measurable.comp (hm _ (v q).2)

/-- The last completed event is constant on a right neighborhood,
including when t is exactly an event time. -/
theorem eventually_completed_eq_right (n : ℕ) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, completed n s = completed n t := by
  have hN : 0 < population n := by unfold population; positivity
  have h : Tendsto (fun s => population n * s) (𝓝[≥] t) (𝓝 (population n * t)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _
  filter_upwards [self_mem_nhdsWithin, h.eventually_lt_const (Nat.lt_floor_add_one _)] with s hs hlt
  refine le_antisymm ?_ (Nat.floor_mono (mul_le_mul_of_nonneg_left hs hN.le))
  rcases le_total 0 s with hs' | hs'
  · apply Nat.le_of_lt_succ
    exact (Nat.floor_lt (mul_nonneg hN.le hs')).mpr (by simpa [completed] using hlt)
  · rw [completed,Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hN.le hs')]
    exact Nat.zero_le _

/-- Strict cuts exclude the crossing label at the instant of equality. -/
theorem continuousWithinAt_movingCut_recordAt (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (f : Point d → ℝ) (t : ℝ) :
    ContinuousWithinAt (fun s => recordAt M n ω s (cutTest M (r s) f)) (Ici t) t := by
  let g := fun s => cutTest M (r s) f
  let k := completed n t
  have ht : Tendsto (fun s : ℝ => s) (𝓝[≥] t) (𝓝 t) := nhdsWithin_le_nhds
  have hcut (x) : Tendsto (fun s => g s x) (𝓝[≥] t) (𝓝 (g t x)) := by
    apply tendsto_const_nhds.congr'
    by_cases hx : M.mass x < r t
    · have hr : Tendsto r (𝓝[≥] t) (𝓝 (r t)) := Real.continuous_exp.continuousAt.tendsto.comp ht.neg
      filter_upwards [hr.eventually_const_lt hx] with s hs
      exact (ite_eq_left hx : g t x = f x).trans (ite_eq_left hs).symm
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have h : r s ≤ r t := Real.exp_le_exp.mpr (neg_le_neg hs)
      exact (ite_eq_right hx : g t x = 0).trans (ite_eq_right (not_lt.mpr (h.trans (not_lt.mp hx)))).symm
  have hsum : Tendsto (fun s => recordMean M n ω k (g s)) (𝓝[≥] t)
      (𝓝 (recordMean M n ω k (g t))) :=
    ((tendsto_finsetSum Finset.univ fun i _ => hcut (live M.toSamplerData n ω 0 i)).div_const _).add
      ((tendsto_finsetSum (Finset.range k) fun i _ => hcut (birth M.toSamplerData n ω (i+1))).div_const _)
  have he (s) (hs : completed n s = k) : recordAt M n ω s (g s) =
      recordMean M n ω k (g s) + (population n * s - k) *
        g s (birth M.toSamplerData n ω (k+1)) / population n := by
    simp only [recordAt,hs]
    split_ifs with h
    · simp [h]
    · rfl
  change Tendsto (fun s => recordAt M n ω s (g s)) _ (𝓝 (recordAt M n ω t (g t)))
  rw [he t rfl]
  exact (hsum.add ((((ht.const_mul (population n)).sub_const (k:ℝ)).mul
    (hcut (birth M.toSamplerData n ω (k+1)))).div_const _)).congr'
      ((eventually_completed_eq_right n t).mono fun s hs => (he s hs).symm)

end NestedSampling
