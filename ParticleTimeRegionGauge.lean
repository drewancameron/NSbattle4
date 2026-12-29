module

public import ParticleTimeVolumeBirth
import all ParticleTimeVolumeBirth

/-! # Improvements measured inside a fixed region

The volume still available inside a measurable region of finite volume
is bounded even when the initial likelihood is arbitrarily small.
A strict record *inside* this region with little change in that volume
costs at most a constant times the change allowed. The constant does
not depend on the region or the location of the starting label.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {S : Set (Point d)}

/-- The volume inside `S` strictly above the given likelihood. -/
def timeRegionVolume (S : Set (Point d)) (x : Point d) : ℝ :=
  volume.real (S ∩ {y | M.likelihood x < M.likelihood y})

theorem timeRegionVolume_nonneg (S : Set (Point d)) (x : Point d) :
    0 ≤ timeRegionVolume M S x := measureReal_nonneg

theorem timeRegionVolume_le (hfin : volume S ≠ ⊤) (x : Point d) :
    timeRegionVolume M S x ≤ volume.real S :=
  measureReal_mono inter_subset_left hfin

theorem measurable_timeRegionVolume (hS : MeasurableSet S) :
    Measurable (timeRegionVolume M S) := by
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hm : MeasurableSet {p : Point d × Point d |
      p.2 ∈ S ∧ M.likelihood p.1 < M.likelihood p.2} :=
    (hS.preimage measurable_snd).inter
      (measurableSet_lt (hL.comp measurable_fst) (hL.comp measurable_snd))
  exact (measurable_measure_prodMk_left (ν := volume) hm).ennreal_toReal

theorem timeRegionVolume_anti (hfin : volume S ≠ ⊤) {x y : Point d}
    (h : M.likelihood x ≤ M.likelihood y) : timeRegionVolume M S y ≤ timeRegionVolume M S x :=
  measureReal_mono (fun _ hy => ⟨hy.1,h.trans_lt hy.2⟩)
    (measure_ne_top_of_subset inter_subset_left hfin)

/-- For a fixed starting point the shells in the region are nested.
Their union has volume bounded by the same upper bound as each shell. -/
theorem timeRegionVolume_shell_volume (hS : MeasurableSet S) (hfin : volume S ≠ ⊤)
    (x : Point d) (u : ℝ) (hu : 0 ≤ u) :
    volume.real {y | y ∈ S ∧ M.likelihood x < M.likelihood y ∧
      timeRegionVolume M S x - u ≤ timeRegionVolume M S y} ≤ u := by
  let D := S ∩ {y | M.likelihood x < M.likelihood y}
  let B (a : ℝ) := D ∩ {y | a < M.likelihood y}
  have hf : volume D ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hfin
  have hm (a : ℝ) : MeasurableSet (B a) :=
    (hS.inter (measurableSet_lt measurable_const M.toSamplerData.likelihood_measurable)).inter
      (measurableSet_lt measurable_const M.toSamplerData.likelihood_measurable)
  have hB : Antitone B := fun _ _ h _ hy => ⟨hy.1,h.trans_lt hy.2⟩
  let I := {a : ℝ | timeRegionVolume M S x - u ≤ volume.real (B a)}
  have hI : IsLowerSet I := fun _ _ h ha => ha.trans
    (measureReal_mono (hB h) (measure_ne_top_of_subset inter_subset_left hf))
  have : I.OrdConnected := hI.ordConnected
  let A := fun a : I => D \ B a
  have hA : Monotone A := fun _ _ h => sdiff_subset_sdiff Subset.rfl (hB h)
  have hU : {y | y ∈ S ∧ M.likelihood x < M.likelihood y ∧
      timeRegionVolume M S x - u ≤ timeRegionVolume M S y} ⊆ ⋃ a, A a := by
    rintro y ⟨hs,hy,hr⟩
    have he : B (M.likelihood y) = S ∩ {z | M.likelihood y < M.likelihood z} :=
      Subset.antisymm (fun _ hz => ⟨hz.1.1,hz.2⟩)
        (fun _ hz => ⟨⟨hz.1,hy.trans hz.2⟩,hz.2⟩)
    have hi : M.likelihood y ∈ I := by
      change timeRegionVolume M S x - u ≤ volume.real (B (M.likelihood y))
      rw [he]
      exact hr
    exact mem_iUnion.mpr ⟨⟨M.likelihood y,hi⟩,⟨hs,hy⟩,fun h => lt_irrefl (M.likelihood y) h.2⟩
  have hle : volume (⋃ a, A a) ≤ ENNReal.ofReal u := by
    rw [hA.measure_iUnion]
    refine iSup_le fun a => ?_
    have hsub : B a ⊆ D := inter_subset_left
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top_of_subset sdiff_subset hf) hu).mpr
    change volume.real (D \ B a) ≤ u
    rw [measureReal_sdiff hsub (hm a) hf]
    exact sub_le_comm.mp a.property
  exact ENNReal.toReal_le_of_le_ofReal hu ((measure_mono hU).trans hle)

/-- At a completed history with a tracked maximum, a strict record in
`S` reducing the regional volume by at most `u` costs at most `C*u`.
The region is fixed before taking the conditional probability. -/
theorem time_region_birth :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (Point d)), MeasurableSet S → volume S ≠ ⊤ →
      ∀ (u : ℝ), 0 < u → ∀ (n j : ℕ) (i : Label n) (A : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n j] A →
      (∀ ω ∈ A, wideBest M n i ω j) →
      (runLaw M.toSamplerData n).real (A ∩ {ω |
        birth M.toSamplerData n ω (j+1) ∈ S ∧
        M.likelihood (live M.toSamplerData n ω j i) <
          M.likelihood (birth M.toSamplerData n ω (j+1)) ∧
        timeRegionVolume M S (live M.toSamplerData n ω j i) - u ≤
          timeRegionVolume M S (birth M.toSamplerData n ω (j+1))}) ≤
        C*u * (runLaw M.toSamplerData n).real A := by
  have hc := replacementSpatialConstant_nonneg M
  refine ⟨replacementSpatialConstant M + 1,by positivity,?_⟩
  intro S hS hfin u hu n j i A hA hi
  let B := fun x => {y | y ∈ S ∧ M.likelihood x < M.likelihood y ∧
    timeRegionVolume M S x - u ≤ timeRegionVolume M S y}
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hV := measurable_timeRegionVolume M hS
  have hB : MeasurableSet {p : Point d × Point d | p.2 ∈ B p.1} :=
    (hS.preimage measurable_snd).inter
      ((measurableSet_lt (hL.comp measurable_fst) (hL.comp measurable_snd)).inter
        (measurableSet_le ((hV.comp measurable_fst).sub_const u) (hV.comp measurable_snd)))
  have hf (x) : volume (B x) ≠ ⊤ := measure_ne_top_of_subset (fun _ h => h.1) hfin
  refine (volume_birth_bound M B hB hf (fun x => timeRegionVolume_shell_volume M hS hfin x u hu.le)
    n j i A hA ?_).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hu.le) measureReal_nonneg)
  intro ω hw a h
  exact h.2.1.not_ge ((Finset.le_sup' (fun r => M.likelihood (live M.toSamplerData n ω j r))
    (Finset.mem_univ a)).trans_eq (Eq.symm (hi ω hw)))

end ParticleReview.Shrinking
