module

public import RecordCutFiniteCLT
public import MovingCutMeasurability

/-! # Raw fixed records and strict moving cuts as càdlàg paths (G5.24–25) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d m l a : ℕ} {H : ℝ}

/-- The left value retains every record on the crossing shell. Freeze the
interpolated weights at t before taking the finite sums of pointwise limits.
This also covers simultaneous crossings at a mesh knot or at H. -/
theorem tendsto_movingCut_recordAt_left (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (t : ClockInterval H) :
    Tendsto (fun s : ClockInterval H => recordAt M n ω s (cutTest M (r s) f))
      (𝓝[<] t) (𝓝 (recordAt M n ω t (fun x => if M.mass x ≤ r t then f x else 0))) := by
  let g (s : ClockInterval H) := cutTest M (r s) f
  let h := fun x => if M.mass x ≤ r t then f x else 0
  have ht : Tendsto (fun s : ClockInterval H => (s : ℝ)) (𝓝[<] t) (𝓝 (t : ℝ)) :=
    continuous_subtype_val.continuousWithinAt.tendsto
  have hx (x) : Tendsto (fun s => g s x) (𝓝[<] t) (𝓝 (h x)) := by
    apply tendsto_const_nhds.congr'
    by_cases he : M.mass x ≤ r t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hh : M.mass x < r s := he.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg hs))
      exact (ite_eq_left he : h x = f x).trans (ite_eq_left hh).symm
    · have hr : Tendsto (fun s : ClockInterval H => r s) (𝓝[<] t) (𝓝 (r t)) :=
        Real.continuous_exp.continuousAt.tendsto.comp ht.neg
      filter_upwards [hr.eventually_lt_const (lt_of_not_ge he)] with s hs
      exact (ite_eq_right he : h x = 0).trans (ite_eq_right hs.not_gt).symm
  have hmean (k) : Tendsto (fun s => recordMean M n ω k (g s)) (𝓝[<] t)
      (𝓝 (recordMean M n ω k h)) :=
    ((tendsto_finsetSum Finset.univ fun i _ => hx (live M.toSamplerData n ω 0 i)).div_const _).add
      ((tendsto_finsetSum (Finset.range k) fun i _ => hx (birth M.toSamplerData n ω (i+1))).div_const _)
  have hfixed : Tendsto (fun s => recordAt M n ω t (g s)) (𝓝[<] t)
      (𝓝 (recordAt M n ω t h)) := by
    simp only [recordAt]
    split_ifs
    · exact hmean _
    · exact (hmean _).add (((hx _).const_mul _).div_const _)
  apply hfixed.congr_dist
  have hlim : Tendsto (fun s : ClockInterval H => B * ((t : ℝ) - s)) (𝓝[<] t) (𝓝 0) := by
    simpa using (ht.const_sub (t : ℝ)).const_mul B
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.dist_eq]
  apply abs_recordAt_sub_le M n ω s.2.1 (le_of_lt hs)
  intro x
  simp only [g,cutTest]
  split_ifs
  · exact hb x
  · rw [abs_zero]; exact (abs_nonneg _).trans (hb x)

theorem continuousWithinAt_recordCut_right (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) (i : Fin m ⊕ Fin l) :
    ContinuousWithinAt (fun s : ClockInterval H => fluctuation M F n ω s (recordCutCoord i)) (Ici t) t := by
  cases i with
  | inl j =>
    obtain ⟨hf,B,hB⟩ := physicalWordSpan_measurable_bound M
      (fun j => (F.continuous_base j).measurable) F.bounded_base (F.record_span j)
    exact (continuous_centeredRecord_bounded M n ω (t.2.1.trans t.2.2) hf hB).continuousWithinAt
  | inr j =>
    obtain ⟨B,hB⟩ := F.bounded_base j
    have hr : ContinuousWithinAt (fun s : ℝ => Real.sqrt (population n) *
        (recordAt M n ω s (cutTest M (r s) (F.base j)) - fluidLiveMean M s (F.base j))) (Ici (t : ℝ)) t :=
      continuousWithinAt_const.mul
        ((continuousWithinAt_movingCut_recordAt M n ω (F.base j) t).sub
          (continuous_fluidLiveMean_borel M (F.continuous_base j).measurable hB).continuousWithinAt)
    exact hr.comp continuous_subtype_val.continuousWithinAt (fun _ hs => hs)

theorem tendsto_recordCut_left (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) (i : Fin m ⊕ Fin l) :
    ∃ y, Tendsto (fun s : ClockInterval H => fluctuation M F n ω s (recordCutCoord i)) (𝓝[<] t) (𝓝 y) := by
  cases i with
  | inl j =>
    obtain ⟨hf,B,hB⟩ := physicalWordSpan_measurable_bound M
      (fun j => (F.continuous_base j).measurable) F.bounded_base (F.record_span j)
    exact ⟨_,(continuous_centeredRecord_bounded M n ω (t.2.1.trans t.2.2) hf hB).continuousWithinAt.tendsto⟩
  | inr j =>
    obtain ⟨B,hB⟩ := F.bounded_base j
    have hc : Continuous (fun s : ClockInterval H => fluidLiveMean M s (F.base j)) :=
      (continuous_fluidLiveMean_borel M (F.continuous_base j).measurable hB).comp continuous_subtype_val
    exact ⟨_,((tendsto_movingCut_recordAt_left M n ω hB t).sub
      hc.continuousWithinAt.tendsto).const_mul (Real.sqrt (population n))⟩

/-- Every run gives one vector path in the raw space, with no exceptional
event or restriction on the configuration of ties. -/
def recordCutRawPath (M : Model d) (F : Tests M m l) (_hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (n : ℕ) (ω : Noise M.toSamplerData n) : DPath H (Fin a) where
  val t j := fluctuation M F n ω t (recordCutCoord (i j))
  rightContinuous t := tendsto_pi_nhds.mpr fun j => (continuousWithinAt_recordCut_right M F n ω t (i j)).tendsto
  leftLimit t := by
    choose y hy using fun j => tendsto_recordCut_left M F n ω t (i j)
    exact ⟨y,tendsto_pi_nhds.mpr hy⟩

@[simp] theorem recordCutRawPath_apply (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval H) (j : Fin a) :
    (recordCutRawPath M F hH i n ω).val t j = fluctuation M F n ω t (recordCutCoord (i j)) := rfl

end NestedSampling
