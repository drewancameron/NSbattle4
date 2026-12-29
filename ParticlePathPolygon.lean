module

public import RecordCutPolygonError
public import AsymptoticPathTightness
public import J1UniformTransfer
public import ObservationSupMoments
public import FixedRecordPathCLT
public import JointRecordSourceFiniteCLT

/-! # From finite evaluations to a common path law on the physical rows

G5.31–32 apply whenever the raw vector has a measurable finite-jump expansion
and the stated coordinate moduli. The distribution at the first knot follows
from the finite-dimensional law, even when the interval is a singleton.
The last knot is the actual endpoint, including on a shortened final cell.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {B : ℝ}

/-- Hypotheses on unmodified rows. The envelope in each coordinate may depend
on the population. The modulus takes the row limit before shrinking δ. -/
structure PathInput (M : Model d) (B : ℝ)
    (W : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ) : Prop where
  hB : 0 ≤ B
  jumps : ∀ n, finiteJumpExpansion (fun ω (t : ClockInterval B) => W n ω t)
  right : ∀ n ω t, t ∈ Ico 0 B → ∀ i, ContinuousWithinAt (fun s => W n ω s i) (Ici t) t
  bound : ∀ n i, ∃ C : ℝ, ∀ ω (t : ClockInterval B), |W n ω t i| ≤ C
  modulus : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
    let Y := fun ω => timeModulus (fun t : ClockInterval B => W n ω t i) δ
    MemLp Y 2 (runLaw M.toSamplerData n) ∧ lpNorm Y 2 (runLaw M.toSamplerData n) ≤ ε

/-- The continuous realization of the prescribed mesh polygon, including B. -/
def pathPolygon (W : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ) (B : ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) : LimitPaths B (Fin a) :=
  polygonPath (by omega : 0 < n+2) B (W n ω)

namespace PathInput
variable {W : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ}
    (h : PathInput M B W)
include h

theorem measurable_value (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 B) (i : Fin a) :
    Measurable (fun ω => W n ω t i) :=
  (measurable_pi_apply i).comp ((h.jumps n).measurable_value ⟨t,ht⟩)

theorem measurable_polygon (n : ℕ) : Measurable (pathPolygon W B n) :=
  measurable_polygonPath (by omega : 0 < n+2) (W n) (h.measurable_value n)

/-- The vector maximum and level supremum are both taken before expectation. -/
theorem error :
    let E := fun n ω => pathSup B (W n ω - polygon B (n+2) (W n ω))
    (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  polygon_pathSup_error_of_timeModulus h.hB (runLaw M.toSamplerData) W
    h.measurable_value h.right h.bound h.modulus

theorem error_le (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval B) :
    ‖W n ω t - pathPolygon W B n ω t‖ ≤ pathSup B (W n ω - polygon B (n+2) (W n ω)) := by
  obtain ⟨C,hC⟩ := (h.jumps n).bounded ω
  let P := pathPolygon W B n ω
  refine le_ciSup (f := fun s : ClockInterval B => ‖W n ω s - P s‖)
    ⟨C + ‖P‖,forall_mem_range.mpr fun s => (norm_sub_le _ _).trans ?_⟩ t
  exact add_le_add (hC (mem_range_self s)) (P.norm_coe_le_norm s)

/-- Joint convergence for the actual càdlàg vector and the continuous polygon
with one common time change for all entries. -/
theorem weak (Q : ProbabilityMeasure (LimitPaths B (Fin a)))
    (hQ : TendstoInDistribution (pathPolygon W B) atTop id (runLaw M.toSamplerData) Q.toMeasure) :
    J1Weak B (runLaw M.toSamplerData) Q.toMeasure W pathValue ∧
    UniformWeak B (runLaw M.toSamplerData) Q.toMeasure
      (fun n ω => polygon B (n+2) (W n ω)) pathValue := by
  obtain ⟨_,hi,ht⟩ := h.error
  refine ⟨⟨fun n => (h.jumps n).path,continuousDPath,fun _ => ae_of_all _ fun _ _ => rfl,
    ae_of_all _ (fun w t => by simp [continuousDPath,pathValue,t.2]),inferInstance,inferInstance,?_⟩,
    ⟨pathPolygon W B,id,fun _ => ae_of_all _ fun _ _ => rfl,
      ae_of_all _ (fun w t => by simp [pathValue,t.2]),inferInstance,inferInstance,hQ⟩⟩
  exact tendstoInDistribution_DPath_of_uniform_L2 hQ (fun n => (h.jumps n).measurable_path h.hB)
    hi ht h.error_le

def coord (W : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ) (B : ℝ)
    (n : ℕ) (i : Fin a) (ω : Noise M.toSamplerData n) : C(ClockInterval B, ℝ) :=
  ⟨fun t => pathPolygon W B n ω t i,
    (continuous_apply i).comp (pathPolygon W B n ω).continuous⟩

theorem measurable_coord (n : ℕ) (i : Fin a) : Measurable (coord W B n i) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply i).comp (ContinuousMap.measurable_iff_eval.mp (h.measurable_polygon n) t)

theorem tight_coord (i : Fin a)
    (hz : IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map fun ω => W n ω 0 i)) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (coord W B n i)) := by
  apply isTightMeasureSet_of_asymptotic_timeModulus_lpNorm h.hB _ _
    (fun n => h.measurable_coord n i)
  · have he (n) (ω : Noise M.toSamplerData n) : coord W B n i ω ⟨0,le_rfl,h.hB⟩ =
        W n ω 0 i := by
      change polygon B (n+2) (W n ω) 0 i = _
      by_cases h0 : B = 0
      · simp [polygon,h0]
      · simp [polygon,h0,Ne.symm h0]
    simp_rw [he]
    exact hz
  · intro ε hε
    exact polygon_timeModulus_lpNorm_of_raw i W
      (fun n ω => ⟨_, (h.bound n i).choose_spec ω⟩)
      (fun n δ => (continuous_timeModulus δ).measurable.comp (h.measurable_coord n i))
      (h.modulus i) hε

theorem coord_error (t : ClockInterval B) (i : Fin a) :
    let Y := fun n ω => coord W B n i ω t - W n ω t i
    (∀ n, MemLp (Y n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (Y n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  intro Y
  obtain ⟨_,hi,ht⟩ := h.error
  have hm (n) : Measurable (Y n) :=
    (ContinuousMap.measurable_iff_eval.mp (h.measurable_coord n i) t).sub
      (h.measurable_value n t t.2 i)
  have hd (n ω) : ‖Y n ω‖ ≤ pathSup B (W n ω - polygon B (n+2) (W n ω)) := by
    change ‖pathPolygon W B n ω t i - W n ω t i‖ ≤ _
    rw [norm_sub_rev]
    exact (norm_le_pi_norm (W n ω t - pathPolygon W B n ω t) i).trans (h.error_le n ω t)
  exact ⟨fun n => (hi n).mono' (hm n).aestronglyMeasurable (ae_of_all _ (hd n)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => lpNorm_nonneg)
      (fun n => lpNorm_mono_real (hi n) (hd n))⟩

/-- G5.32. The raw finite-dimensional law fixes the continuous path law for
every finite list, including repetitions and singular covariance matrices. -/
theorem clt
    (K : ∀ p : ℕ, (Fin p → ClockInterval B) → (Fin p → Fin a) → Matrix (Fin p) (Fin p) ℝ)
    (hK : ∀ (p : ℕ) (t : Fin p → ClockInterval B) (i : Fin p → Fin a),
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun j => W n ω (t j) (i j)))
        atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (K p t i))) :
    ∃ Q : ProbabilityMeasure (LimitPaths B (Fin a)),
      TendstoInDistribution (pathPolygon W B) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      (∀ (p : ℕ) (t : Fin p → ClockInterval B) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (K p t i)) ∧
      J1Weak B (runLaw M.toSamplerData) Q.toMeasure W pathValue ∧
      UniformWeak B (runLaw M.toSamplerData) Q.toMeasure
        (fun n ω => polygon B (n+2) (W n ω)) pathValue := by
  let L (p : ℕ) (t : Fin p → ClockInterval B) (j : Fin p → Fin a) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
    ⟨multivariateGaussian 0 (K p t j), inferInstance⟩
  have ht (i : Fin a) : IsTightMeasureSet (range fun n =>
      (runLaw M.toSamplerData n).map (coord W B n i)) := by
    apply h.tight_coord
    let z : ClockInterval B := ⟨0,le_rfl,h.hB⟩
    have h0 := (hK 1 (fun _ => z) (fun _ => i)).continuous_comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    have ht := isTightMeasureSet_of_isCompact_closure
      (h0.tendsto.isCompact_insert_range.closure_of_subset (subset_insert _ _))
    exact ht.subset (by rintro _ ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,rfl⟩)
  have hd (p : ℕ) (t : Fin p → ClockInterval B) (j : Fin p → Fin a) :
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun k => coord W B n (j k) ω (t k)))
        atTop id (runLaw M.toSamplerData) (L p t j).toMeasure :=
    vector_clt_of_row_L2
      (x := fun n ω k => W n ω (t k) (j k))
      (y := fun n ω k => coord W B n (j k) ω (t k))
      (hK p t j) (fun n k => h.measurable_value n _ (t k).2 (j k))
      (fun n k => ContinuousMap.measurable_iff_eval.mp (h.measurable_coord n (j k)) (t k))
      (fun k => h.coord_error (t k) (j k))
  obtain ⟨Q,hQ,hL⟩ := exists_vectorPathLaw_of_coordinate_limits h.hB (runLaw M.toSamplerData)
    (fun n ω i => coord W B n i ω) h.measurable_coord ht L hd
  exact ⟨Q,hQ,fun p t j => congrArg Subtype.val (hL p t j),h.weak Q hQ⟩

end PathInput
end ParticleReview
