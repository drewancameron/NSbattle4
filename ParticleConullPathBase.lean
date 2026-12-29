module

public import ParticlePathScale

/-! # Path laws on arbitrary input rows

The covariance is specified on the closed interval, including both endpoints.
The raw vector, the polygon, and all their moment statements use the same
Gaussian law. Agreement of two full paths on a single event suffices to
transport mixed evaluations and powers of the path supremum. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
namespace ParticleReview.Conull
variable {a : ℕ} {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]

/-- The scheduled path conclusion with a general input law in each row. -/
structure PathLimit (μ : ∀ n, Measure (Ω n)) (H : ℝ)
    (W : ∀ n, Ω n → ℝ → Fin a → ℝ)
    (K : ℝ → Fin a → ℝ → Fin a → ℝ)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop where
  evaluations : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
    (pathCovariance K t i).PosSemidef ∧
      (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (pathCovariance K t i)
  raw : J1Weak H μ Q.toMeasure W pathValue
  uniform : UniformWeak H μ Q.toMeasure (fun n ω => polygon H (n+2) (W n ω)) pathValue
  rawMoments : ProjectedPathMoments H μ W Q K
  polygonMoments : ProjectedPathMoments H μ (fun n ω => polygon H (n+2) (W n ω)) Q K

namespace PathLimit
variable {H : ℝ} {μ : ∀ n, Measure (Ω n)} {ν : ∀ n, Measure (Ω' n)}
    {W : ∀ n, Ω n → ℝ → Fin a → ℝ} {V : ∀ n, Ω' n → ℝ → Fin a → ℝ}
    {K L : ℝ → Fin a → ℝ → Fin a → ℝ} {Q : ProbabilityMeasure (LimitPaths H (Fin a))}

/-- Only values of the covariance on the observation square matter. -/
theorem congr_cov (h : PathLimit μ H W K Q)
    (he : ∀ s t : ClockInterval H, ∀ i j, L s i t j = K s i t j) : PathLimit μ H W L Q := by
  have hm {X : ∀ n, Ω n → ℝ → Fin a → ℝ} (hx : ProjectedPathMoments H μ X Q K) :
      ProjectedPathMoments H μ X Q L := by
    refine ⟨⟨hx.mixed, hx.uniformMean, ?_⟩, hx.finiteRow, hx.finiteLimit, hx.evenBound,
      hx.supMoments⟩
    intro ε hε
    filter_upwards [hx.uniformCov ε hε] with n hn s t i j
    rw [he]
    exact hn s t i j
  refine ⟨?_, h.raw, h.uniform, hm h.rawMoments, hm h.polygonMoments⟩
  intro p t i
  have hc : pathCovariance L t i = pathCovariance K t i := by
    ext u v
    exact he _ _ _ _
  rw [hc]
  exact h.evaluations p t i

theorem of_scheduled {d : ℕ} {M : Model d}
    {X : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ}
    (h : ScheduledPathCLT M H X K Q) : PathLimit (runLaw M.toSamplerData) H X K Q :=
  ⟨h.evaluations, h.raw, h.uniform, h.rawMoments, h.polygonMoments⟩

theorem identDistrib_of_inputs {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {ρ : Measure A} {σ : Measure B} {f : A → B}
    (hf : MeasurePreserving f ρ σ) {X : A → C} {Y : B → C}
    (hm : Measurable Y) (he : Y ∘ f =ᵐ[ρ] X) : IdentDistrib X Y ρ σ := by
  refine ⟨(hm.comp hf.measurable).aemeasurable.congr he, hm.aemeasurable, ?_⟩
  rw [← hf.map_eq, Measure.map_map hm hf.measurable]
  exact Measure.map_congr he.symm

theorem moments_transfer (h : ProjectedPathMoments H μ W Q K)
    {f : ∀ n, Ω n → Ω' n} (hf : ∀ n, MeasurePreserving (f n) (μ n) (ν n))
    (he : ∀ n, ∀ᵐ ω ∂μ n, V n (f n ω) = W n ω)
    (hm : ∀ n (t : ClockInterval H) i, Measurable (fun ζ => V n ζ t i))
    (hs : ∀ n, Measurable (fun ζ => pathSup H (V n ζ))) :
    ProjectedPathMoments H ν V Q K := by
  have hval (n) (t : ClockInterval H) (i) :
      IdentDistrib (fun ω => W n ω t i) (fun ζ => V n ζ t i) (μ n) (ν n) := by
    apply identDistrib_of_inputs (hf n) (hm n t i)
    filter_upwards [he n] with ω hω
    exact congrFun (congrFun hω t) i
  have hsup (n j : ℕ) :
      IdentDistrib (fun ω => pathSup H (W n ω) ^ j) (fun ζ => pathSup H (V n ζ) ^ j)
        (μ n) (ν n) := by
    apply identDistrib_of_inputs (hf n) ((hs n).pow_const j)
    filter_upwards [he n] with ω hω
    exact congrArg (fun w => pathSup H w ^ j) hω
  refine ⟨⟨?_, ?_, ?_⟩, fun n j => (hsup n j).integrable_snd (h.finiteRow n j),
    h.finiteLimit, ?_, fun j hj => (h.supMoments j hj).congr fun n => (hsup n j).integral_eq⟩
  · intro k t c
    have hprod (n) : IdentDistrib (fun ω => coordinateProduct t c (W n ω))
        (fun ζ => coordinateProduct t c (V n ζ)) (μ n) (ν n) := by
      apply identDistrib_of_inputs (hf n)
      · exact Finset.measurable_fun_prod _ fun i _ => hm n (t i) (c i)
      filter_upwards [he n] with ω hω
      exact congrArg (coordinateProduct t c) hω
    obtain ⟨hi,hl,ht⟩ := h.mixed k t c
    exact ⟨fun n => (hprod n).integrable_snd (hi n), hl,
      ht.congr fun n => (hprod n).integral_eq⟩
  · intro ε hε
    filter_upwards [h.uniformMean ε hε] with n hn t i
    rw [← (hval n t i).integral_eq]
    exact hn t i
  · intro ε hε
    filter_upwards [h.uniformCov ε hε] with n hn s t i j
    have hp : IdentDistrib (fun ω => W n ω s i * W n ω t j)
        (fun ζ => V n ζ s i * V n ζ t j) (μ n) (ν n) := by
      apply identDistrib_of_inputs (hf n) ((hm n s i).mul (hm n t j))
      filter_upwards [he n] with ω hω
      exact congrArg (fun w => w s i * w t j) hω
    rw [covEntry, ← hp.integral_eq, ← (hval n s i).integral_eq, ← (hval n t j).integral_eq]
    exact hn s t i j
  · intro k hk
    obtain ⟨B,hB⟩ := h.evenBound k hk
    exact ⟨B, fun n => (hsup n (2*k)).integral_eq.symm.trans_le (hB n)⟩

end PathLimit
end ParticleReview.Conull
