module

public import ParticleGrowingPolygonDrift
public import ParticleGrowingPolygonIncrement
public import ParticleGrowingPolygonMoment
public import FixedPathProducts
import all DriftPathTightness

/-! # Tightness of finite vectors of record polygons at vanishing batch fraction

The fixed-record part of G3.48 on [0,H], including H = 0. Drift and
innovations are dependent paths on the same physical row. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Filter Topology
open scoped NNReal ENNReal
namespace ParticleReview.Growing
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem isTightMeasureSet_driftPath_unit (hrev : S.Reversible) (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    IsTightMeasureSet (range fun n => (runLaw M (K n)).map (driftPath S (K n) (H := H) f)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ,_,hδ,hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hd := ENNReal.ofReal_pos.mp hδ
  obtain ⟨C,hC,h⟩ := fluctuations_bound_all S hrev K hp 1 (by decide) hH
  obtain ⟨r,hr⟩ := exists_gt (C/δ)
  have hr0 := (div_nonneg hC hd.le).trans_lt hr
  let R : ℝ≥0 := ⟨r,hr0.le⟩
  obtain ⟨U,hK,hin⟩ := compact_drift_family hH R
  refine ⟨U,hK,?_⟩
  rintro _ ⟨n,rfl⟩
  obtain ⟨Z,hn,hm,hl,hz⟩ := h n hf hb
  rw [Nat.cast_one] at hm hl
  have htail : runLaw M (K n) {ω | r ≤ Z ω} ≤ ε := by
    rw [← ofReal_measureReal]
    refine (ENNReal.ofReal_le_ofReal ?_).trans hδε.le
    apply le_of_mul_le_mul_left _ hr0
    apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) (hm.integrable le_rfl) r).trans
    rw [lpNorm_one_eq_integral_norm hm.aestronglyMeasurable] at hl
    exact (integral_mono_ae (hm.integrable le_rfl)
      (hm.integrable le_rfl).norm (ae_of_all _ fun x => le_abs_self _)).trans
      (hl.trans ((div_lt_iff₀ hd).mp hr).le)
  rw [Measure.map_apply (measurable_driftPath S (K n) hf) hK.isClosed.measurableSet.compl]
  refine (measure_mono ?_).trans htail
  intro ω hω
  by_contra! h'
  have hR : Z ω ≤ R := (lt_of_not_ge h').le
  apply hω
  apply hin _ (driftPath_lipschitz S (K n) f ω (R := R) (fun j hj => (hz ω j hj).2.2.trans hR))
  have hi := (hz ω 0 (by simpa [time] using hH)).1.trans hR
  rw [driftPath_eq]
  simpa [cellWeight] using hi

/-- The centered record polygon for one fixed bounded Borel mark. -/
theorem isTightMeasureSet_fixedRecordPath (hrev : S.Reversible) (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M (K n)).map (fixedRecordPath S (K n) (H := H) f)) := by
  let : ∀ n, MeasurableSpace (Noise M (K n)) := fun n => inferInstance
  obtain ⟨B,hb⟩ := bf
  obtain ⟨g,hg,bg,he⟩ := exists_unit_mark hf hb
  let T := C(ClockInterval H, ℝ)
  let X (n : ℕ) (ω : Noise M (K n)) : Bool → T
    | false => driftPath S (K n) g ω
    | true => fixedInnovationPath S (K n) g ω
  have hm n b : Measurable fun ω => X n ω b := by
    cases b
    · exact measurable_driftPath S (K n) hg
    · exact measurable_fixedInnovationPath S (K n) hg
  have ht (b) : IsTightMeasureSet (range fun n => (runLaw M (K n)).map (fun ω => X n ω b)) := by
    cases b
    · exact isTightMeasureSet_driftPath_unit S hrev K hp hH hg bg
    · exact isTightMeasureSet_fixedInnovationPath S K hH hg bg
  let F (x : Bool → T) := B • (x false + x true)
  have hc : Continuous F := by unfold F T; fun_prop
  have h n : fixedRecordPath S (K n) (H := H) f = F ∘ X n := by
    rw [he,fixedRecordPath_const_mul]
    funext ω
    exact congrArg (fun z : T => B • z) (sub_add_cancel _ _).symm
  simp_rw [h]
  exact isTightMeasureSet_map_continuous_comp (fun n => runLaw M (K n)) (fun n => Measurable.of_eval (hm n))
    (isTightMeasureSet_map_coordinates (fun n => runLaw M (K n)) X hm ht) hc

/-- Joint tightness on continuous vector paths, with the uniform norm. -/
theorem isTightMeasureSet_recordVector (hrev : S.Reversible) (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hH : 0 ≤ H)
    {a : ℕ} (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M (K n)).map (fun ω =>
      ContinuousMap.pi (fun i => fixedRecordPath S (K n) (H := H) (f i) ω))) := by
  let : ∀ n, MeasurableSpace (Noise M (K n)) := fun n => inferInstance
  let X n (ω : Noise M (K n)) i := fixedRecordPath S (K n) (H := H) (f i) ω
  have hm n i : Measurable fun ω => X n ω i := measurable_fixedRecordPath S (K n) (hf i)
  exact isTightMeasureSet_map_continuous_comp (fun n => runLaw M (K n)) (X := X)
    (f := (ContinuousMap.pi : (Fin a → C(ClockInterval H, ℝ)) → LimitPaths H (Fin a)))
    (fun n => Measurable.of_eval (hm n))
    (isTightMeasureSet_map_coordinates (fun n => runLaw M (K n)) X hm
      (fun i => isTightMeasureSet_fixedRecordPath S hrev K hp hH (hf i) (bf i)))
    continuous_pi_fixedPaths

end ParticleReview.Growing
