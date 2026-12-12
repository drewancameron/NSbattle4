module

public import PolygonTimeModulus
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Countable determination of the strict time modulus of a right-continuous path (G5.25) -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NestedSampling
variable {H : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- Clipping the rational mesh at the two endpoints includes the actual value at H. -/
private theorem exists_clippedRat_right (hH : 0 ≤ H) (t : ClockInterval H) :
    ∃ u : ℕ → ℚ, Tendsto (fun j => projIcc 0 H hH (u j : ℝ)) atTop (𝓝[≥] t) := by
  obtain ⟨u, -, hu, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto (t : ℝ)
  refine ⟨u,tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩⟩
  · simpa only [projIcc_val, Function.comp_apply, Function.comp_def, mem_Ici] using (continuous_projIcc (h := hH)).continuousAt.tendsto.comp ht
  · exact Eventually.of_forall fun j => by
      simpa only [projIcc_val, Function.comp_apply, Function.comp_def, mem_Ici] using monotone_projIcc hH (hu j).le

/-- Every pair in the open time band can be approximated from the right while
remaining in that band. Only countably many deterministic evaluations are needed. -/
theorem measurable_timeModulus_of_right_on_interval (hH : 0 ≤ H) (δ : ℝ)
    {e : Ω → ClockInterval H → ℝ} (hm : ∀ t, Measurable fun ω => e ω t)
    (hr : ∀ ω t, ContinuousWithinAt (e ω) (Ici t) t)
    (hb : ∀ ω, ∃ B : ℝ, ∀ t, |e ω t| ≤ B) :
    Measurable fun ω => timeModulus (e ω) δ := by
  let T (q : ℚ) : ClockInterval H := projIcc 0 H hH q
  let Q := {q : ℚ × ℚ // dist (T q.1) (T q.2) < δ}
  let F (ω : Ω) (q : Q) := dist (e ω (T q.val.1)) (e ω (T q.val.2))
  have hbound (ω) : BddAbove (range (F ω)) :=
    ⟨timeModulus (e ω) δ, forall_mem_range.mpr fun q => dist_le_timeModulus (hb ω) q.2⟩
  have he (ω) : timeModulus (e ω) δ = ⨆ q, F ω q := by
    apply le_antisymm
    · apply timeModulus_le (Real.iSup_nonneg fun _ => dist_nonneg)
      intro s t hst
      obtain ⟨u,hu⟩ := exists_clippedRat_right hH s
      obtain ⟨v,hv⟩ := exists_clippedRat_right hH t
      have hevent : ∀ᶠ j in atTop, dist (T (u j)) (T (v j)) < δ :=
        ((tendsto_nhdsWithin_iff.mp hu).1.dist (tendsto_nhdsWithin_iff.mp hv).1).eventually_lt_const hst
      apply le_of_tendsto (((hr ω s).tendsto.comp hu).dist ((hr ω t).tendsto.comp hv))
      filter_upwards [hevent] with j hj
      exact le_ciSup (hbound ω) (⟨(u j, v j),hj⟩ : Q)
    · exact Real.iSup_le (fun q => dist_le_timeModulus (hb ω) q.2) (timeModulus_nonneg (hb ω) δ)
  simp_rw [he]
  exact Measurable.iSup fun q => (hm (T q.val.1)).dist (hm (T q.val.2))

/-- The real-clock version requires right continuity only below the terminal
time. The assigned terminal value is included in the modulus. -/
theorem measurable_timeModulus_of_right (hH : 0 ≤ H) {e : Ω → ℝ → ℝ}
    (hm : ∀ t ∈ Icc 0 H, Measurable (fun ω => e ω t))
    (hr : ∀ ω t, t ∈ Ico 0 H → ContinuousWithinAt (e ω) (Ici t) t)
    (hb : ∀ ω, ∃ B : ℝ, ∀ t ∈ Icc 0 H, |e ω t| ≤ B) (δ : ℝ) :
    Measurable (fun ω => timeModulus (fun t : ClockInterval H => e ω t) δ) := by
  apply measurable_timeModulus_of_right_on_interval hH δ (fun t => hm _ t.2) _ (fun ω =>
    ⟨(hb ω).choose, fun t => (hb ω).choose_spec _ t.2⟩)
  intro ω t
  rcases t.2.2.eq_or_lt with ht | ht
  · have hsingleton : Ici t = {t} := by
      ext s
      exact ⟨fun h => Subtype.ext (le_antisymm (s.2.2.trans_eq ht.symm) h), fun h => (mem_singleton_iff.mp h) ▸ le_rfl⟩
    rw [hsingleton]
    exact continuousWithinAt_singleton
  · exact (hr ω t ⟨t.2.1,ht⟩).comp continuous_subtype_val.continuousWithinAt (fun _ h => h)

end NestedSampling
