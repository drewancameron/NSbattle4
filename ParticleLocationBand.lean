module

public import ParticleLocationSquare

/-! # Prescribed curved bands under a restricted square prior

After conditioning, both the score rank and the crossing time use
the conditional band mass. One simulator serves all prescribed bands
of intermediate mass, including for disconnected restrictions. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open CurvedRidge Menu

variable {A : Set (ℝ × ℝ)} {m : ℕ}

/-- The strict comparison has a null boundary under the new rank law.
No regularity of the truncation set is needed beyond measurability. -/
theorem restricted_rank_band (hA : MeasurableSet A) (ha : 0 < prior.real A) (w : ℝ) :
    ∀ᵐ x ∂restricted A, RandomRank.scoreRank (restricted A) score x <
      (restricted A).real (band w) ↔ x ∈ band w := by
  let π := restricted A
  let : IsProbabilityMeasure π := restricted_probability ha
  let : NullSingletonClass (π.map score) := Hard.truncated_atomless hA ha
  let : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  let c := 1 + Real.exp (-(64 * w))
  have hn : ∀ᵐ x ∂π, RandomRank.scoreRank π score x ≠ RandomRank.above π score c :=
    (RandomRank.scoreRank_preserving π measurable_score).quasiMeasurePreserving.ae
      (show ∀ᵐ z ∂unitDraw, z ≠ RandomRank.above π score c from
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton _))
  rw [← cut_band w]
  filter_upwards [hn] with x hx
  change RandomRank.above π score (score x) < RandomRank.above π score c ↔ c < score x
  exact ⟨fun h => lt_of_not_ge fun he => h.not_ge (RandomRank.above_antitone π score he),
    fun h => lt_of_le_of_ne (RandomRank.above_antitone π score h.le) hx⟩

/-- At any intermediate band mass the tolerance exists for the
chosen simulator, independently of the particular jump densities. -/
theorem band_fits {hm : 0 < m} (hA : MeasurableSet A) (ha : 0 < prior.real A)
    {F : Family (ℝ × ℝ) (restricted A)}
    (S : Simulation (Plateau.witness m hm) (RandomRank.scoreRank (restricted A) score) F)
    (h : letI := restricted_probability ha; S.lift.VectorInference score)
    (w : ℝ) (hw : 0 < (restricted A).real (band w)) (hu : (restricted A).real (band w) < 1) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    ∃ δ > 0, S.Fits score δ (-Real.log (π.real (band w))) ∧
      (∀ᵐ x ∂π, RandomRank.scoreRank π score x < r (-Real.log (π.real (band w))) ↔ x ∈ band w) := by
  intro π hπ
  let g : PositivePayoff 2 :=
    { value := score ∘ S.lift.encode
      measurable := measurable_score.comp S.lift.measurable_encode
      pos := fun x => score_pos (S.lift.encode x)
      bound := 2
      bounded := fun x => (abs_of_pos (score_pos (S.lift.encode x))).trans_le (score_le _) }
  obtain ⟨δ,hδ,ht,hgap⟩ := g.crossing_at_mass (Plateau.witness m hm) hw hu
  refine ⟨δ,hδ,S.fits_at h measurable_score (fun x => (score_pos x).le) score_bound hδ ht.le ?_,?_⟩
  · rw [← S.lift.gap_eq S.hz measurable_score]
    exact hgap
  · rw [r,neg_neg,Real.exp_log hw]
    exact restricted_rank_band hA ha w

/-- The tolerance can be chosen before the fitting coordinates, ridge
and reports. Its fluid crossing selects exactly the prescribed band
almost surely under the restricted prior. -/
theorem truncated_band (hA : MeasurableSet A) (ha : 0 < prior.real A) (hm : 0 < m) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    ∃ S : Simulation (Plateau.witness m hm) (RandomRank.scoreRank π score) (ellipse hA ha),
      (∀ (p : Gate.Shape) (j : Fin m) x,
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          ((S.lift.presentation p).draw j x) = (volume[|disc]).map (propose A p x)) ∧
      S.lift.VectorInference score ∧
      ∀ w : ℝ, 0 < π.real (band w) → π.real (band w) < 1 → ∃ δ > 0,
        S.Fits score δ (-Real.log (π.real (band w))) ∧
        (∀ᵐ x ∂π, RandomRank.scoreRank π score x < r (-Real.log (π.real (band w))) ↔
          x ∈ band w) := by
  intro π hπ
  obtain ⟨S,hd,h,_⟩ := truncated_ridge hA ha hm
  refine ⟨S,hd,h,fun w hw hu => ?_⟩
  exact band_fits hA ha S h w hw hu

/-- Under conditioning on the wider band the mass is the ratio of
the two original masses. -/
theorem band_in_band_mass {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    (restricted (band v)).real (band u) ∈ Icc (u / (2*v)) (2*u / v) := by
  have hs : band u ⊆ band v := fun _ h => (mem_band.mp h).trans_le huv
  have he : (restricted (band v)).real (band u) =
      prior.real (band u) / prior.real (band v) := by
    rw [restricted,measureReal_def,cond_apply (measurableSet_band v),
      inter_eq_self_of_subset_right hs,ENNReal.toReal_mul,ENNReal.toReal_inv,inv_mul_eq_div]
    rfl
  obtain ⟨hu₀,hu₁⟩ := prior_real_band hu.le (huv.trans hv)
  have hp := hu.trans_le huv
  obtain ⟨hv₀,hv₁⟩ := prior_real_band hp.le hv
  rw [he]
  exact ⟨div_le_div₀ measureReal_nonneg hu₀ (hp.trans_le hv₀) hv₁,
    div_le_div₀ (by positivity) hu₁ hp hv₀⟩

theorem small_band_mass :
    (restricted (band (1/4))).real (band (1/128)) ∈ Icc (1/64:ℝ) (1/16) := by
  obtain ⟨hl,hu⟩ := band_in_band_mass (u := 1/128) (v := 1/4) (by norm_num)
    (by norm_num) (by norm_num)
  constructor <;> linarith only [hl,hu]

theorem small_band_fit (hm : 0 < m) :
    let π := restricted (band (1/4))
    let ha : 0 < prior.real (band (1/4)) := (band_mass_mem (by norm_num) (by norm_num)).1
    let _ : IsProbabilityMeasure π := restricted_probability ha
    ∃ S : Simulation (Plateau.witness m hm) (RandomRank.scoreRank π score)
        (ellipse (measurableSet_band (1/4)) ha), ∃ δ > 0,
      S.Fits score δ (-Real.log (π.real (band (1/128)))) ∧
      (∀ᵐ x ∂π, RandomRank.scoreRank π score x < r (-Real.log (π.real (band (1/128)))) ↔
        x ∈ band (1/128)) := by
  intro π ha hπ
  obtain ⟨S,_,_,h⟩ := truncated_band (measurableSet_band (1/4)) ha hm
  exact ⟨S,h (1/128) (lt_of_lt_of_le (by norm_num) small_band_mass.1)
    (lt_of_le_of_lt small_band_mass.2 (by norm_num))⟩

end ParticleReview.Location
