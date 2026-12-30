module

public import ParticleSliceRetained
public import ParticleSliceDrift

/-! # Positive births with a retained flag

Each eligible seed has probability of a positive birth at least the
positive-score mass in its own section. The minimum of these finitely
many masses works simultaneously for all seeds and positive cuts. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {r : ℕ}
    (ν : Measure (Fin r)) (π : Measure X) (μ : Measure Ω)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    {z L : Fin r × X → ℝ} {a : ℝ} {F : ℝ → Fin r × X → Ω → Fin r × X}

omit [IsProbabilityMeasure ν] in
private theorem flag_ac (hν : ∀ i, ν {i} ≠ 0) (i : Fin r) :
    π.map (Prod.mk i) ≪ ν.prod π := by
  rw [← Measure.dirac_prod]
  exact (Pool.dirac_ac ν hν i).prod Measure.AbsolutelyContinuous.rfl

omit [IsProbabilityMeasure ν] in
theorem retained_section_drift (hν : ∀ i, ν {i} ≠ 0)
    (hz : Measurable z) (hu : (ν.prod π).map z = unitDraw)
    (hp : ∀ i b, 0 < b → 0 < cdf π (fun y => z (i,y)) b)
    (hL : Measurable L) (ha : 0 < a) (hs : ∀ᵐ x ∂ν.prod π, 0 < L x ↔ z x < a)
    (i : Fin r) (b : ℝ) (hb : 0 < b) (x : X) :
    let ρ := (Slice.exact π (fun y => z (i,y)) b x).map (Prod.mk i)
    (∀ᵐ y ∂ρ, 0 < z y) ∧
      cdf π (fun y => z (i,y)) a ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂ρ := by
  let t := fun y => z (i,y)
  have ht : Measurable t := hz.comp measurable_prodMk_left
  have hc := flag_ac ν π hν i
  have hn := hc.map hz
  rw [hu, Measure.map_map hz measurable_prodMk_left] at hn
  have : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  have : NullSingletonClass (π.map t) := ⟨fun _ => hn (measure_singleton _)⟩
  have hw : ∀ᵐ y ∂π, 0 < L (i,y) ↔ z (i,y) < a :=
    ae_of_ae_map measurable_prodMk_left.aemeasurable (hs.filter_mono hc.ae_le)
  constructor
  · have he : π {y | t y < b} ≠ 0 := by
      intro he
      have h : 0 < (π {y | t y < b}).toReal := hp i b hb
      simp [he] at h
    rw [exact_pos he]
    have hy : ∀ᵐ y ∂π, 0 < t y :=
      ae_of_ae_map measurable_prodMk_left.aemeasurable ((rank_pos hz hu).filter_mono hc.ae_le)
    exact (ae_map_iff measurable_prodMk_left.aemeasurable
      (measurableSet_lt measurable_const hz)).mpr
        (hy.filter_mono (Measure.AbsolutelyContinuous.ae_le cond_absolutelyContinuous))
  · have he : ∀ᵐ y ∂π, 0 < L (i,y) ↔ (cdf π t ∘ t) y < cdf π t a := by
      filter_upwards [hw,cdf_cut π ht a] with y hy h
      exact hy.trans h
    have hm : Measurable (fun y => if 0 < L y then (1:ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const hL) measurable_const measurable_const
    have h := exact_drift ((continuous_cdf π ht).measurable.comp ht) (cdf_uniform π ht)
      (hL.comp (measurable_prodMk_left (x := i))) (hp i a ha) (cdf_le_one π t a) he (hp i b hb) x
    rw [exact_cdf π ht b x] at h
    rw [integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable]
    exact h

theorem retained_drift (hν : ∀ i, ν {i} ≠ 0)
    (hz : Measurable z) (hu : (ν.prod π).map z = unitDraw)
    (hp : ∀ i b, 0 < b → 0 < cdf π (fun y => z (i,y)) b)
    (hL : Measurable L) (ha : 0 < a)
    (hs : ∀ᵐ x ∂ν.prod π, 0 < L x ↔ z x < a)
    (hd : ∀ b x, 0 < b → z x ≤ b → μ.map (F b x) =
      (Slice.exact π (fun y => z (x.1,y)) b x.2).map (Prod.mk x.1)) :
    (∀ b x, 0 < b → z x ≤ b → ∀ᵐ y ∂μ.map (F b x), 0 < z y) ∧
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ IsLeast (Set.range (fun i => cdf π (fun y => z (i,y)) a)) q ∧
      ∀ b x, 0 < b → z x ≤ b →
      q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂μ.map (F b x) := by
  have h := retained_section_drift ν π hν hz hu hp hL ha hs
  constructor
  · intro b x hb hx
    rw [hd b x hb hx]
    exact (h x.1 b hb x.2).1
  · let := nonempty_of_isProbabilityMeasure ν
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
      (fun i => cdf π (fun y => z (i,y)) a) Finset.univ_nonempty
    have hmin : IsLeast (Set.range (fun j => cdf π (fun y => z (j,y)) a))
        (cdf π (fun y => z (i,y)) a) := by
      refine ⟨⟨i,rfl⟩,?_⟩
      rintro _ ⟨j,rfl⟩
      exact hi j (Finset.mem_univ _)
    refine ⟨_,hp i a ha,cdf_le_one π _ _,hmin,fun b x hb hx => ?_⟩
    rw [hd b x hb hx]
    exact (hi x.1 (Finset.mem_univ _)).trans (h x.1 b hb x.2).2

end ParticleReview.Slice
