module

public import PolygonModulusLimit
public import MovingCutMeasurability
public import RecordCutPolygonTightness

/-! # Uniform L² interpolation error of the actual record and strict-cut vector (G5.31) -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NestedSampling
variable {H : ℝ} {ι : Type*} [Fintype ι]

/-- For a finite vector of bounded right-continuous paths, the uniform distance
to its polygon is determined by countably many evaluations including H. -/
theorem measurable_polygon_pathSup_error {Ω : Type*} [MeasurableSpace Ω] (hH : 0 ≤ H)
    {N : ℕ} (hN : 0 < N) (w : Ω → ℝ → ι → ℝ)
    (hm : ∀ t ∈ Icc 0 H, ∀ i, Measurable (fun ω => w ω t i))
    (hr : ∀ ω t, t ∈ Ico 0 H → ∀ i, ContinuousWithinAt (fun s => w ω s i) (Ici t) t)
    (hb : ∀ ω i, ∃ B : ℝ, ∀ t : ClockInterval H, |w ω t i| ≤ B) :
    Measurable (fun ω => pathSup H (w ω - polygon H N (w ω))) := by
  let e (ω : Ω) (t : ℝ) := ‖w ω t - polygon H N (w ω) t‖
  have he : (fun ω => pathSup H (w ω - polygon H N (w ω))) = supError H e := by
    funext ω
    simp only [supError,e,abs_norm,pathSup,Pi.sub_apply]
  rw [he]
  apply measurable_supError_of_right hH
  · intro t ht
    have hp := ContinuousMap.measurable_iff_eval.mp (measurable_polygonPath hN w hm)
      (⟨t,ht⟩ : ClockInterval H)
    exact ((Measurable.of_eval (hm _ ht)).sub hp).norm
  · intro ω t ht
    have hp := continuousOn_polygon hN H (w ω) t (Ico_subset_Icc_self ht)
    have hp' := hp.mono_of_mem_nhdsWithin (show Icc 0 H ∈ 𝓝[≥] t from
      mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
    exact ((continuousWithinAt_pi.mpr (hr ω t ht)).sub hp').norm
  · intro ω
    have hn : 0 ≤ vectorTimeModulus H (w ω) (2/N) :=
      Real.iSup_nonneg fun i => timeModulus_nonneg (hb ω i) _
    refine ⟨vectorTimeModulus H (w ω) (2/N),fun t ht => ?_⟩
    unfold e
    rw [abs_norm]
    refine (pi_norm_le_iff_of_nonneg hn).mpr ?_
    intro i
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (polygon_error_le_timeModulus hN (w ω) i (hb ω i) ⟨t,ht⟩).trans
      (le_ciSup (f := fun j => timeModulus (fun u : ClockInterval H => w ω u j) (2/N))
        (finite_range _).bddAbove i)



/-- Joint G5.31 in the vector maximum norm. The coordinate list can be empty.
The deterministic envelope may depend on the row and coordinate. -/
theorem polygon_pathSup_error_of_timeModulus (hH : 0 ≤ H)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (w : ∀ n, Ω n → ℝ → ι → ℝ)
    (hm : ∀ n t, t ∈ Icc 0 H → ∀ i, Measurable (fun ω => w n ω t i))
    (hr : ∀ n ω t, t ∈ Ico 0 H → ∀ i,
      ContinuousWithinAt (fun s => w n ω s i) (Ici t) t)
    (hb : ∀ n i, ∃ B : ℝ, ∀ ω (t : ClockInterval H), |w n ω t i| ≤ B)
    (hw : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let Y := fun ω => timeModulus (fun t : ClockInterval H => w n ω t i) δ
      MemLp Y 2 (μ n) ∧ lpNorm Y 2 (μ n) ≤ ε) :
    let E := fun n ω => pathSup H (w n ω - polygon H (n+2) (w n ω))
    (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (μ n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (μ n)) atTop (𝓝 0) := by
  intro E
  choose B hB using hb
  have hb' (n) (ω : Ω n) (i : ι) : ∃ b : ℝ, ∀ t : ClockInterval H, |w n ω t i| ≤ b :=
    ⟨_,hB n i ω⟩
  have he (n) : Measurable (E n) :=
    measurable_polygon_pathSup_error hH (by omega : 0 < n+2) (w n) (hm n) (hr n) (hb' n)
  let Y (n : ℕ) (i : ι) (ω : Ω n) :=
    timeModulus (fun t : ClockInterval H => w n ω t i) (2 / population n)
  have hn (n i ω) : 0 ≤ Y n i ω := timeModulus_nonneg (hb' n ω i) _
  have hy (n i) : MemLp (Y n i) 2 (μ n) := by
    have hm' : Measurable (Y n i) := measurable_timeModulus_of_right hH
      (e := fun ω t => w n ω t i) (fun t ht => hm n t ht i)
      (fun ω t ht => hr n ω t ht i) (fun ω => ⟨B n i,fun _ ht => hB n i ω ⟨_,ht⟩⟩) _
    apply MemLp.of_bound hm'.aestronglyMeasurable (|B n i| + |B n i|)
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (hn n i ω)]
    apply timeModulus_le (by positivity)
    intro s t _
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add ((hB n i ω s).trans (le_abs_self _))
      ((hB n i ω t).trans (le_abs_self _)))
  have hsum (n) : MemLp (∑ i, Y n i) 2 (μ n) := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := Y n) (fun i _ => hy n i)
  have hdom (n) (ω : Ω n) : ‖E n ω‖ ≤ (∑ i, Y n i) ω := by
    have h0 : 0 ≤ E n ω := Real.iSup_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg h0,Finset.sum_apply]
    apply (pathSup_polygon_error_le (by omega : 0 < n+2) (w n ω) (hb' n ω)).trans
    rw [show ((n+2 : ℕ):ℝ) = population n by simp [population]]
    exact Real.iSup_le (fun i => Finset.single_le_sum (f := fun j => Y n j ω)
      (fun j _ => hn n j ω) (Finset.mem_univ i)) (Finset.sum_nonneg fun i _ => hn n i ω)
  refine ⟨he,fun n => (hsum n).mono' (he n).aestronglyMeasurable (ae_of_all _ (hdom n)),?_⟩
  have ht (i : ι) : Tendsto (fun n => lpNorm (Y n i) 2 (μ n)) atTop (𝓝 0) :=
    lpNorm_tendsto_zero_of_mesh_modulus (μ := μ) (E := fun n => Y n i)
      (fun n ω (t : ClockInterval H) => w n ω t i) (fun n ω => hb' n ω i) (hw i)
      (fun n ω => (abs_of_nonneg (hn n i ω)).le)
  have hs : Tendsto (fun n => ∑ i, lpNorm (Y n i) 2 (μ n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => ht i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => lpNorm_nonneg)
    (fun n => (lpNorm_mono_real (hsum n) (hdom n)).trans (lpNorm_sum_le
      (fun i _ => hy n i) (by norm_num)))


/-- The uniform-distance step of G5.32 follows from G5.31 on the actual row laws.
For each finite record and moving-cut list the supremum includes the initial
record and the assigned terminal value, including a shortened final mesh cell. -/
theorem recordCut_polygon_pathSup_error {d m l : ℕ} (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (i : ι → Fin m ⊕ Fin l) :
    let W := fun n ω t j => fluctuation M F n ω t (recordCutCoord (i j))
    let E := fun n ω => pathSup H (W n ω - polygon H (n+2) (W n ω))
    (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  polygon_pathSup_error_of_timeModulus hH (runLaw M.toSamplerData)
    (fun n ω t j => fluctuation M F n ω t (recordCutCoord (i j)))
    (fun n t _ j => measurable_recordCutValue M F n t (i j))
    (fun n ω t ht j => continuousWithinAt_recordCutValue M F n ω (i j) t ht.1)
    (fun n j => recordCut_raw_bound M F n H (i j))
    (fun j _ hε => recordCut_raw_modulus_lpNorm M F hH (i j) hε)

/-- The same bound written with the projection taken after interpolation
of the full challenge vector. -/
theorem recordCut_pathSup_projected_polygon_error {d m l : ℕ} (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (i : ι → Fin m ⊕ Fin l) :
    let E := fun n ω => pathSup H (fun t j => fluctuation M F n ω t (recordCutCoord (i j)) -
      polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord (i j)))
    (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  have he n (ω : Noise M.toSamplerData n) :
      polygon H (n+2) (fun t j => fluctuation M F n ω t (recordCutCoord (i j))) =
        fun t j => polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord (i j)) := by
    funext t j
    unfold polygon
    split_ifs <;> rfl
  simpa only [he, Pi.sub_def] using recordCut_polygon_pathSup_error M F hH i

end NestedSampling
