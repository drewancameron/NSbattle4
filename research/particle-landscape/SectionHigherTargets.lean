-- Public contracts for higher moments of exact and growing shared sections.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace SectionHigherTargets
open ParticleReview.Pool ParticleReview.Growing ParticleReview.Location ParticleReview.Shared
attribute [local irreducible] Pool.pickIndex Pool.pick

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η : Measure W} [IsProbabilityMeasure η]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f L : X → ℝ} {F : ℝ → X → Ω → X} {H δ r : ℝ}
    {J : ∀ n, DirectNoise X Ω n → ℕ} {p k d : ℕ} {v : Fin p → X → ℝ}
    (S : SectionRun π μ η D Q z F)

section
include S

theorem innovation (hH : 0 ≤ H) (hp : 0 < p) :
    ∃ C : ℝ, ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      ∀ n, ∃ M : DirectNoise X Ω n → ℝ, MemLp M p (directLaw π μ n) ∧
        lpNorm M p (directLaw π μ n) ≤ C ∧ ∀ ζ j, j ≤ NestedSampling.completed n H →
          |(∑ i ∈ Finset.range j, sectionInnovation μ z F (discounted f n i) i ζ) /
            Real.sqrt (population n)| ≤ M ζ := by
  obtain ⟨C,_,h⟩ := section_maximal_lp hH p hp
  exact ⟨C,fun {f} hf hb n => h (directLaw π μ n) (sectionFiltration X Ω n)
    (fun i => sectionInnovation μ z F (discounted f n i) i)
    (fun i => measurable_sectionInnovation μ S.rank S.draw (hf.const_mul _) n i)
    (fun i ζ => by simpa using abs_sectionInnovation_le μ z F (abs_discounted hb n i) i ζ)
    (fun i => condExp_sectionInnovation π μ S.rank S.draw (hf.const_mul _)
      (abs_discounted hb n i) n i) n⟩

theorem maximal (hH : 0 ≤ H) (hp : 0 < p) :
    ∃ C : ℝ, ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      ∀ n, ∃ M : DirectNoise X Ω n → ℝ, MemLp M p (directLaw π μ n) ∧
        lpNorm M p (directLaw π μ n) ≤ C ∧ ∀ ζ j, j ≤ NestedSampling.completed n H →
          |sectionReport π z F f j ζ| ≤ M ζ :=
  S.total_maximal_lp hH p hp

theorem bounded_index (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hm : ∀ n, Measurable (J n)) (hT : 0 ≤ H) (hb : ∀ n ζ, J n ζ ≤ NestedSampling.completed n H)
    (hp : 0 < p) :
    ∃ C : ℝ, ∀ n, MemLp (fun ζ => sectionReport π z F f (J n ζ) ζ) p (directLaw π μ n) ∧
      lpNorm (fun ζ => sectionReport π z F f (J n ζ) ζ) p (directLaw π μ n) ≤ C := by
  refine S.total_lp hf bf hm ⟨H,hT,fun _ => ?_⟩ p hp
  simp [not_lt.mpr (hb _ _)]

theorem totals (hH : 0 ≤ H) (hv : ∀ i, Measurable (v i))
    (bv : ∀ i, ∃ C : ℝ, ∀ x, |v i x| ≤ C) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) (hc : SectionCapped π μ J) (j : Fin k → Fin p) :
    let G := multivariateGaussian 0 (sectionResponseMatrix π D Q z v H)
    Tendsto (fun n => ∫ ζ, ∏ a, sectionReport π z F (v (j a)) (J n ζ) ζ ∂directLaw π μ n)
      atTop (𝓝 (∫ x, ∏ a, x (j a) ∂G)) :=
  (S.mixed_totals hH hv bv hm hJ hc j).2.2

-- At zero, every entry is a prior covariance, including the off-diagonal ones.
theorem initial (hv : ∀ i, Measurable (v i)) (bv : ∀ i, ∃ C : ℝ, ∀ x, |v i x| ≤ C) :
    SectionMixedMoments π μ (fun _ ζ i => sectionReport π z F (v i) 0 ζ)
      (fun i j => covariance (v i) (v j) π) := by
  have hcurve (i) : sectionBackwardCurve D Q z (v i) 0 0 = v i := by
    funext x
    simp [sectionBackwardCurve,sectionBackwardTest,sectionClamp,sectionPrimitive]
  have he : sectionResponseMatrix π D Q z v 0 = (fun i j => covariance (v i) (v j) π) := by
    funext i j
    simp only [sectionResponseMatrix,sectionResponseCov,sectionCurveCov,hcurve,
      intervalIntegral.integral_same,add_zero]
  rw [← he]
  intro k j
  simpa only [NestedSampling.completed,mul_zero,Nat.floor_zero] using
    S.mixed_totals le_rfl hv bv (fun _ => measurable_const) (section_deterministic π μ le_rfl)
      (section_capped_deterministic π μ le_rfl) j

theorem projection (hH : 0 ≤ H) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J)
    (hc : SectionCapped π μ J) (hr : 0 < r) :
    let G := sectionBackwardCurve D Q z f H
    Tendsto (fun n => ∫ ζ, |sectionReport π z F f (J n ζ) ζ -
      sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ| ^ r
        ∂directLaw π μ n) atTop (𝓝 0) :=
  (S.total_projection_Lp hH hf bf hm hJ hc hr).2

theorem joint (hH : 0 ≤ H) (hL : Measurable L) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (h0 : ∀ x, 0 ≤ L x) (hd : 0 < ∫ x, L x ∂π) (q : Fin p → SectionCoordinate X)
    (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J) (hc : SectionCapped π μ J) :
    SectionMixedMoments π μ
      (fun n ζ i => (q i).value π z L (J n ζ) (directHistory z F n ζ))
      (sectionJointMatrix π D Q z L q H) :=
  S.mixed_reports hH hL bL h0 hd q hm hJ hc

theorem stopped (stop : SectionStop π μ z F L δ H) (h0 : ∀ x, 0 ≤ L x)
    (q : Fin p → SectionCoordinate X) (j : Fin k → Fin p) :
    let G := multivariateGaussian 0 (sectionJointMatrix π D Q z L q H)
    let T n := fun ζ => sectionProduct π z L q j (History.index z L δ) n (directHistory z F n ζ)
    (∀ n, Integrable (T n) (directLaw π μ n)) ∧ Integrable (fun x => ∏ a, x (j a)) G ∧
      Tendsto (fun n => ∫ ζ, T n ζ ∂directLaw π μ n) atTop (𝓝 (∫ x, ∏ a, x (j a) ∂G)) :=
  (stop.mixed_reports S h0 q).1 j

theorem deadline (stop : SectionStop π μ z F L δ H) (h0 : ∀ x, 0 ≤ L x)
    (q : Fin p → SectionCoordinate X) (b : ℕ → ℝ) (hb : ∃ t > H, ∀ᶠ n in atTop, t ≤ b n) :
    SectionMixedMoments π μ (fun n ζ i => let P := directHistory z F n ζ
      (q i).value π z L (History.deadline z L δ (b n) n P) P)
      (sectionJointMatrix π D Q z L q H) :=
  (stop.mixed_reports S h0 q).2 b hb

theorem stopped_error (stop : SectionStop π μ z F L δ H) (h0 : ∀ x, 0 ≤ L x)
    (q : SectionCoordinate X) (hr : 0 < r) :
    let G := sectionBackwardCurve D Q z (q.effective π L) H
    let Y n := fun ζ => let P := directHistory z F n ζ
      q.value π z L (History.index z L δ n P) P
    Tendsto (fun n => ∫ ζ, |Y n ζ -
      sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ| ^ r
        ∂directLaw π μ n) atTop (𝓝 0) :=
  (stop.projection_Lp S h0 q hr).1.2

end

variable {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {T : Draws D Q z ρ ν} {m : ℕ → ℕ}
    (run : SectionRun π (ρ.prod unitDraw) η D Q z (exactDraw T.d T.G))
    (stop : SectionStop π (ρ.prod unitDraw) z (exactDraw T.d T.G) L δ H)

include run stop

theorem pool (ht : T.TracksOrder d π m L δ) (h0 : ∀ x, 0 ≤ L x)
    (q : Fin p → SectionCoordinate X) (j : Fin k → Fin p) (hk : k ≤ 2*d) :
    let G := multivariateGaussian 0 (sectionJointMatrix π D Q z L q H)
    Tendsto (fun n => ∫ ζ, sectionProduct π z L q j (History.index z L δ) n
      (directHistory z (auxiliary (m n) z T.d T.g) n ζ) ∂directLaw π (ρ.prod (blockLaw ν (m n))) n)
      atTop (𝓝 (∫ x, ∏ a, x (j a) ∂G)) :=
  (ht.mixed_reports run stop h0 q j hk).1.2.2

variable [MeasurableEq X] [∀ w, NullSingletonClass ((Q w).map z)]

theorem explicit_rate (d : ℕ) :
    T.TracksOrder d π (orderPool d) L δ :=
  T.tracks_order d run stop (orderPool_lower d _)

theorem pool_deadline (h0 : ∀ x, 0 ≤ L x) (q : Fin p → SectionCoordinate X)
    (j : Fin k → Fin p) (hk : k ≤ 2*d) (b : ℕ → ℝ) (hb : ∃ t > H, ∀ᶠ n in atTop, t ≤ b n) :
    T.PoolMixedMoment π (orderPool d) L q j (fun n => History.deadline z L δ (b n) n)
      (sectionJointMatrix π D Q z L q H) :=
  ((explicit_rate run stop d).mixed_reports run stop h0 q j hk).2 b hb

theorem all_degrees (hm : ∀ l : ℕ, ∀ᶠ n in atTop, population n ^ l ≤ (m n : ℝ) + 1)
    (h0 : ∀ x, 0 ≤ L x) (q : Fin p → SectionCoordinate X) (j : Fin k → Fin p) :
    T.PoolMixedMoment π m L q j (History.index z L δ) (sectionJointMatrix π D Q z L q H) :=
  (T.mixed_superpower run stop hm h0 q j).1

#print axioms innovation
#print axioms maximal
#print axioms bounded_index
#print axioms totals
#print axioms initial
#print axioms projection
#print axioms joint
#print axioms stopped
#print axioms deadline
#print axioms stopped_error
#print axioms pool
#print axioms explicit_rate
#print axioms pool_deadline
#print axioms all_degrees
end SectionHigherTargets
