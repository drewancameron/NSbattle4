module

public import SpatialEnvelope
public import PotentialRays

/-! # Lebesgue volume above a live likelihood

A proposal that improves the likelihood but reduces the volume by at
most u must enter a set of volume at most u. All the sets used in this
comparison lie in one bounded sublevel of the potential.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The volume strictly above the likelihood at the given point. -/
def timeVolume (x : Point d) : ℝ :=
  volume.real {y | M.likelihood x < M.likelihood y}

theorem timeVolume_nonneg (x : Point d) : 0 ≤ timeVolume M x := measureReal_nonneg

theorem measurable_timeVolume : Measurable (timeVolume M) := by
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hm : MeasurableSet {p : Point d × Point d | M.likelihood p.1 < M.likelihood p.2} :=
    measurableSet_lt (hL.comp measurable_fst) (hL.comp measurable_snd)
  exact (measurable_measure_prodMk_left (ν := volume) hm).ennreal_toReal

theorem timeVolume_finite (x : Point d) :
    volume {y | M.likelihood x < M.likelihood y} ≠ ⊤ := by
  obtain ⟨K,hK,hsub⟩ := Filter.mem_cocompact.mp
    (M.tendsto_potential_cocompact (Ici_mem_atTop (M.V x)))
  refine measure_ne_top_of_subset ?_ (hK.measure_lt_top.ne)
  intro y hy
  rw [mem_ofPred_eq,M.likelihood_lt_iff_mass_lt,M.mass_lt_iff_potential_lt] at hy
  exact by_contra fun hn => hy.not_ge (hsub hn)

theorem timeVolume_anti {x y : Point d} (h : M.likelihood x ≤ M.likelihood y) :
    timeVolume M y ≤ timeVolume M x :=
  measureReal_mono (fun _ hy => h.trans_lt hy) (timeVolume_finite M x)

/-- Shells with the same lower likelihood are nested. The measure
of their union is the supremum of their measures. -/
theorem timeVolume_shell_volume (x : Point d) (u : ℝ) (hu : 0 ≤ u) :
    volume.real {y | M.likelihood x < M.likelihood y ∧ timeVolume M x - u ≤ timeVolume M y} ≤ u := by
  let S := {y | M.likelihood x < M.likelihood y}
  let B (a : ℝ) := S ∩ {y | a < M.likelihood y}
  have hf : volume S ≠ ⊤ := timeVolume_finite M x
  have hm (a : ℝ) : MeasurableSet (B a) :=
    (measurableSet_lt measurable_const M.toSamplerData.likelihood_measurable).inter
      (measurableSet_lt measurable_const M.toSamplerData.likelihood_measurable)
  have hB : Antitone B := fun _ _ h _ hy => ⟨hy.1,h.trans_lt hy.2⟩
  let I := {a : ℝ | timeVolume M x - u ≤ volume.real (B a)}
  have hI : IsLowerSet I := fun _ _ h ha => ha.trans
    (measureReal_mono (hB h) (measure_ne_top_of_subset inter_subset_left hf))
  have : I.OrdConnected := hI.ordConnected
  let A := fun a : I => S \ B a
  have hA : Monotone A := fun _ _ h => sdiff_subset_sdiff Subset.rfl (hB h)
  have hU : {y | M.likelihood x < M.likelihood y ∧ timeVolume M x - u ≤ timeVolume M y} ⊆
      ⋃ a, A a := by
    rintro y ⟨hy,hr⟩
    have he : B (M.likelihood y) = {z | M.likelihood y < M.likelihood z} :=
      inter_eq_self_of_subset_right fun _ hz => hy.trans hz
    have hi : M.likelihood y ∈ I := by
      change timeVolume M x - u ≤ volume.real (B (M.likelihood y))
      rw [he]
      exact hr
    exact mem_iUnion.mpr ⟨⟨M.likelihood y,hi⟩,hy,fun h => lt_irrefl (M.likelihood y) h.2⟩
  have hle : volume (⋃ a, A a) ≤ ENNReal.ofReal u := by
    rw [hA.measure_iUnion]
    refine iSup_le fun a => ?_
    have hsub : B a ⊆ S := inter_subset_left
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top_of_subset sdiff_subset hf) hu).mpr
    change volume.real (S \ B a) ≤ u
    rw [measureReal_sdiff hsub (hm a) hf]
    exact sub_le_comm.mp a.property
  exact ENNReal.toReal_le_of_le_ofReal hu ((measure_mono hU).trans hle)

/-- The same linear bound holds for increments proposed from any seed. -/
theorem timeVolume_shell :
    ∃ C : ℝ, 0 < C ∧ ∀ (s x : Point d) (u : ℝ), 0 < u →
      M.proposal.real {e | M.likelihood x < M.likelihood (s+e) ∧
        timeVolume M x - u ≤ timeVolume M (s+e)} ≤ C*u := by
  let Q := (M.toSamplerData.proposalDensityBound : ℝ)
  have hQ : 0 ≤ Q := NNReal.coe_nonneg _
  refine ⟨Q+1,by positivity,?_⟩
  intro s x u hu
  let A := {y | M.likelihood x < M.likelihood y ∧ timeVolume M x - u ≤ timeVolume M y}
  have hm : MeasurableSet A :=
    (measurableSet_lt measurable_const M.toSamplerData.likelihood_measurable).inter
      (measurableSet_le measurable_const (measurable_timeVolume M))
  have hf : volume A ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ h => h.1) (timeVolume_finite M x)
  let f := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable f volume := (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  have h := M.toSamplerData.integral_translated_proposal_le
    (measurable_const.indicator hm) (indicator_nonneg (fun _ _ => zero_le_one)) hi s
  have he : (∫ e, f (s+e) ∂M.proposal) = M.proposal.real {e | s+e ∈ A} := by
    refine Eq.trans ?_ (integral_indicator_one (μ := M.proposal)
      (hm.preimage (measurable_const_add s)))
    apply integral_congr_ae
    refine ae_of_all _ fun e => ?_
    by_cases he : s+e ∈ A <;> simp [f,he]
  have hh : (∫ y, f y) = volume.real A := integral_indicator_one hm
  exact he.ge.trans (h.trans ((mul_le_mul_of_nonneg_left (hh.le.trans
    (timeVolume_shell_volume M x u hu.le)) hQ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hu.le)))

end ParticleReview.Shrinking
