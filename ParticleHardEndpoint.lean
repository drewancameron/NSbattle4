module

public import ParticleHardFeatures
public import ParticleHardAtom

/-! # Original-prior reports and a sharp limit on the averaged estimate

Fix the truncation and the score first. One simulator works for all
positive ridges. For each tolerance, the same crossing works for every
ridge and bounded physical report. On the original square the raw matrix also
allows a crossing exactly at its first zero trace. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Hard
open Menu CurvedRidge
variable {m : ℕ} {A : Set (ℝ × ℝ)} {L : ℝ × ℝ → ℝ}

/-- The conditional prior in the centres has no auxiliary tie coordinate. -/
theorem truncated_reports (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a) (hb : ∃ C : ℝ, ∀ a, |L a| ≤ C)
    (hpos : 0 < (prior[|A] {a | 0 < L a}).toReal) (hm : 0 < m) :
    let π := prior[|A]
    let _ : IsProbabilityMeasure π := truncated_probability ha
    ∃ D : Lift (Plateau.witness m hm) (π.prod unitDraw) (RandomRank.rank π L)
        (Gate.base hm (fun _ => Kernel.const _ (π.prod unitDraw))),
      ∀ {δ : ℝ}, 0 < δ → ∃ t > 0, ∀ {τ : ℝ} (hτ : 0 < τ),
      let G := ellipsoid.pull (Prod.fst (β := ℝ)) measurable_fst
      let H := D.screened G
      let X := (measurable_fst (β := ℝ) (α := ℝ)).comp (measurable_fst (β := ℝ))
      let Y := (measurable_snd (β := ℝ) (α := ℝ)).comp (measurable_fst (β := ℝ))
      let C := Gate.matrixFit _ D.base_rank X Y hτ
      let i := Gate.matrixClock (π.prod unitDraw) (RandomRank.rank π L)
        (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) hτ
      let f := fun p : (ℝ × ℝ) × ℝ => L p.1
      H.VectorStopped f i δ t ∧ ∀ {u : ℝ × ℝ → ℝ}, Measurable u →
        (∃ U : ℝ, ∀ a, |u a| ≤ U) →
        ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ S, S = C ∨ S = clock ((ℝ × ℝ) × ℝ) i →
          let μ := targetLaw (Plateau.witness m hm) (π.prod unitDraw)
          let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) ((ℝ × ℝ) × ℝ) n → ℕ =>
            Mix.Report μ (fun n ζ => H.targetTotal S n ζ (J n ζ) (u ∘ Prod.fst))
              (∫ a, u a ∂π) V ∧
            Mix.Report μ (fun n ζ => H.targetPosterior S f (u ∘ Prod.fst) n ζ (J n ζ))
              ((∫ a, L a * u a ∂π) / (∫ a, L a ∂π)) W
          R (H.targetIndex S f δ) ∧
          ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
            R (fun n => H.deadlineIndex S f δ (b n) n) := by
  intro π hπ
  obtain ⟨D,law⟩ := conditional_laws hA ha hL h0 hb hpos hm
  obtain ⟨bx,by'⟩ := truncated_coordinates hA ha
  refine ⟨D,?_⟩
  intro δ hδ
  obtain ⟨t,ht,all⟩ := law hδ
  exact ⟨t,ht,(all measurable_fst measurable_snd bx by').2⟩

/-- On a truncated ridge the raw physical covariance and every positive
ridge share the crossing. The variances may depend on the chosen fit. -/
theorem truncated_ridge_reports (hA : MeasurableSet A) (ha : 0 < prior.real A) (hm : 0 < m) :
    let π := prior[|A]
    let _ : IsProbabilityMeasure π := truncated_probability ha
    let z := RandomRank.scoreRank π score
    ∃ D : Lift (Plateau.witness m hm) π z (Gate.base hm (fun _ => Kernel.const _ π)),
      ∀ {δ : ℝ}, 0 < δ → ∃ t > 0,
      let H := D.screened ellipsoid
      let law := fun (C : Selector (ℝ × ℝ) Gate.Shape) (i : ℝ → Gate.Shape) =>
        H.VectorStopped score i δ t ∧ ∀ {u : ℝ × ℝ → ℝ}, Measurable u →
        (∃ U : ℝ, ∀ a, |u a| ≤ U) →
        ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ S, S = C ∨ S = clock (ℝ × ℝ) i →
          let μ := targetLaw (Plateau.witness m hm) π
          let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × ℝ) n → ℕ =>
            Mix.Report μ (fun n ζ => H.targetTotal S n ζ (J n ζ) u) (∫ a, u a ∂π) V ∧
            Mix.Report μ (fun n ζ => H.targetPosterior S score u n ζ (J n ζ))
              ((∫ a, score a * u a ∂π) / (∫ a, score a ∂π)) W
          R (H.targetIndex S score δ) ∧
          ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
            R (fun n => H.deadlineIndex S score δ (b n) n)
      law (Gate.rawFit z D.base_rank measurable_fst measurable_snd)
          (Gate.value π z (Mix.Covariance.features Prod.fst Prod.snd) Gate.rawShape) ∧
      ∀ {τ : ℝ} (hτ : 0 < τ), law (Gate.matrixFit z D.base_rank measurable_fst measurable_snd hτ)
          (Gate.matrixClock π z Prod.fst Prod.snd hτ) := by
  intro π hπ z
  obtain ⟨D,h,raw,regular⟩ := truncated_ridge hA ha hm
  refine ⟨D,?_⟩
  intro δ hδ
  obtain ⟨t,stop⟩ := raw.stopped hδ
  refine ⟨t,stop.positive,?_⟩
  intro H law
  have both (C : Selector (ℝ × ℝ) Gate.Shape) (i : ℝ → Gate.Shape)
      (hs : H.VectorStopped score i δ t)
      (hf : H.TracksVector C i) (hr : H.TracksVector (clock _ i) i) : law C i := by
    refine ⟨hs,?_⟩
    intro u hu bu
    exact h.projects.reports (B := (prior.real A)⁻¹ * 64) (by positivity)
      (fun _ => truncated_averaged hA ha) hs hf hr measurable_score
      (fun a => (score_pos a).le) score_bound hδ hu bu
  refine ⟨both _ _ stop raw.fitted raw.reference,?_⟩
  intro τ hτ
  obtain ⟨_,hs⟩ := (regular hτ).stopped hδ
  exact both _ _ (hs.at_crossing stop.positive.le stop.crossing)
    (regular hτ).fitted (regular hτ).reference

/-- Raw covariance at a prescribed band, including the exact jump at 1/8. -/
theorem raw_reports {hm : 0 < m} {δ w : ℝ} {u : ℝ × ℝ → ℝ}
    {D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score)
      (Gate.base hm (ballBase m))} (h : D.MeanInference score)
    (stop : (D.screened ellipsoid).VectorStopped score ballClock δ (bandTime w))
    (hδ : 0 < δ) (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) :
    let H := D.screened ellipsoid
    ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ S, S = ballFit ∨ S = clock (ℝ × ℝ) ballClock →
      let μ := targetLaw (Plateau.witness m hm) prior
      let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × ℝ) n → ℕ =>
        Mix.Report μ (fun n ζ => H.targetTotal S n ζ (J n ζ) u) (∫ a, u a ∂prior) V ∧
        Mix.Report μ (fun n ζ => H.targetPosterior S score u n ζ (J n ζ))
          ((∫ a, score a * u a ∂prior) / (∫ a, score a ∂prior)) W
      R (H.targetIndex S score δ) ∧
      ∀ b : ℕ → ℝ, (∃ c > bandTime w, ∀ᶠ n in atTop, c ≤ b n) →
        R (fun n => H.deadlineIndex S score δ (b n) n) := by
  have comp := h.compare_raw ellipsoid (B := 64) (by norm_num) (fun _ => ellipsoid_averaged)
    measurable_feature measurable_feature feature_L2 feature_L2
  exact h.projects.reports (B := 64) (by norm_num) (fun _ => ellipsoid_averaged) stop
    comp.fitted comp.reference measurable_score (fun a => (score_pos a).le) score_bound hδ hu bu

/-- An atom on the displayed moving boundary precludes even the
proposal-averaged bound, with no regularity required elsewhere. -/
theorem Atom.not_averaged {R : (ℝ × ℝ) → Measure (ℝ × ℝ)} [∀ a, IsFiniteMeasure (R a)]
    {a : ℝ × ℝ} (ha : 0 < (R a).real {a + Atom.jump}) (C : ℝ) :
    ¬ Averaged ellipsoid R C := by
  intro h
  let d := fun b : ℝ × ℝ => b - a
  have hd : Measurable d := measurable_id.sub measurable_const
  have hm : 0 < ((R a).map d).real {Atom.jump} := by
    rw [map_measureReal_apply hd (measurableSet_singleton _)]
    have he : d ⁻¹' {Atom.jump} = {a + Atom.jump} := by
      ext b
      simp only [d,mem_preimage,mem_singleton_iff,sub_eq_iff_eq_add,add_comm Atom.jump]
    rwa [he]
  obtain ⟨v,_,hv⟩ := Atom.no_lipschitz_of_atom _ hm C
  have hi (p : Gate.Shape) : Measurable (Atom.indicator p) :=
    measurable_const.indicator (measurableSet_Icc.inter
      (measurableSet_lt (continuous_level p).measurable measurable_const))
  have hdiff : Measurable (fun x => |Atom.indicator (Atom.fitted v) x -
      Atom.indicator (Atom.fitted 1) x|) :=
    continuous_abs.measurable.comp ((hi _).sub (hi _))
  rw [integral_map hd.aemeasurable hdiff.aestronglyMeasurable] at hv
  apply hv.not_ge
  have he (p : Gate.Shape) (b : ℝ × ℝ) :
      Atom.indicator p (d b) = (ellipsoid.prob p a b : ℝ) := by
    rw [prob_eq]
    by_cases hp : pass p (b - a) <;> simp [Atom.indicator,d,hp]
  simp only [he]
  exact h (Atom.fitted v) (Atom.fitted 1) a

end ParticleReview.Hard
