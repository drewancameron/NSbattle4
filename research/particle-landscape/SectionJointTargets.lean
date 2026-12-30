-- Public contracts for exact shared sections and growing shared pools.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ProbabilityTheory
namespace SectionJointTargets
open ParticleReview.Pool ParticleReview.Growing ParticleReview.Location
attribute [local irreducible] Pool.pickIndex Pool.pick

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η : Measure W} [IsProbabilityMeasure η]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f g L u : X → ℝ} {F : ℝ → X → Ω → X} {H δ : ℝ}
    {J : ∀ n, DirectNoise X Ω n → ℕ} {p : ℕ} {v : Fin p → X → ℝ}
    (S : SectionRun π μ η D Q z F)

section
include S

theorem linear (hH : 0 ≤ H) (hv : ∀ i, Measurable (v i))
    (bv : ∀ i, ∃ C : ℝ, ∀ x, |v i x| ≤ C) (a : Fin p → ℝ) (s : ℝ) (hs : s ∈ Icc 0 H) (x : X) :
    sectionBackwardCurve D Q z (fun y => ∑ i, a i * v i y) H s x =
      ∑ i, a i * sectionBackwardCurve D Q z (v i) H s x :=
  sectionBackwardCurve_sum D Q S.rank hH hv bv a hs x

theorem quadratic (hH : 0 ≤ H) (hv : ∀ i, Measurable (v i))
    (bv : ∀ i, ∃ C : ℝ, ∀ x, |v i x| ≤ C) (a : Fin p → ℝ) :
    sectionResponseVariance π D Q z (fun x => ∑ i, a i * v i x) H =
      ∑ i, ∑ j, a i * a j * sectionResponseCov π D Q z (v i) (v j) H :=
  sectionResponseVariance_sum D Q S.rank S.uniform hH hv bv a

theorem posterior_diagonal (hH : 0 ≤ H) (hL : Measurable L) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (hu : Measurable u) (bu : ∃ C : ℝ, ∀ x, |u x| ≤ C) :
    let c := fun x => (∫ y, L y ∂π)⁻¹ * sectionContrast π L u x
    sectionResponseCov π D Q z c c H =
      sectionResponseVariance π D Q z (sectionContrast π L u) H / (∫ y, L y ∂π)^2 :=
  sectionResponseCov_posterior π D Q S.rank hH hL bL hu bu

theorem totals (hH : 0 ≤ H) (hv : ∀ i, Measurable (v i))
    (bv : ∀ i, ∃ C : ℝ, ∀ x, |v i x| ≤ C) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) :
    let M := sectionResponseMatrix π D Q z v H
    M.PosSemidef ∧ TendstoInDistribution (Ω := DirectNoise X Ω)
      (m := fun _ => Prod.instMeasurableSpace)
      (fun n ζ => WithLp.toLp 2 (fun i => sectionReport π z F (v i) (J n ζ) ζ))
      atTop id (directLaw π μ) (multivariateGaussian 0 M) :=
  S.joint_total hH hv bv hm hJ

theorem joint (hH : 0 ≤ H) (hL : Measurable L) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (hp : 0 < ∫ x, L x ∂π) (q : Fin p → SectionCoordinate X)
    (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J) :
    let M := sectionJointMatrix π D Q z L q H
    M.PosSemidef ∧ SectionJointGaussian π μ
      (fun n ζ i => (q i).value π z L (J n ζ) (directHistory z F n ζ)) M :=
  S.joint_reports hH hL bL hp q hm hJ

theorem stopped (stop : SectionStop π μ z F L δ H) (q : Fin p → SectionCoordinate X) :
    let M := sectionJointMatrix π D Q z L q H
    let law := fun I : ∀ n, History X n → ℕ =>
      SectionJointGaussian π μ (fun n ζ i => let P := directHistory z F n ζ
                                             (q i).value π z L (I n P) P) M
    M.PosSemidef ∧ law (History.index z L δ) ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      law (fun n => History.deadline z L δ (b n) n) :=
  stop.joint_reports S q

theorem local_bound {B : ℝ → X → ℝ} {K : ℝ} (E : SectionEquation D Q z f B H K)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc 0 H, (directLaw π μ n).real
      {ζ | ε * Real.sqrt (population n) ≤ |responseError π μ z F f B H s ζ|} ≤
        18 / population n ^ 2 := S.response_tail_sq E ε he

theorem mean_square (hH : 0 ≤ H) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    let G := sectionBackwardCurve D Q z f H
    let err := fun n (ζ : DirectNoise X Ω n) => let j := NestedSampling.completed n H
      sectionReport π z F f j ζ - sectionProjection π μ z F (G 0) (sectionCurve G) j ζ
    (∀ n, Integrable (fun ζ => (err n ζ)^2) (directLaw π μ n)) ∧
    Tendsto (fun n => ∫ ζ, (err n ζ)^2 ∂directLaw π μ n) atTop (𝓝 0) :=
  S.total_projection_L2 hH hf bf

theorem index_square (hH : 0 ≤ H) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C) (hp : 0 < ∫ x, L x ∂π)
    (q : SectionCoordinate X) (hm : ∀ n, Measurable (J n)) (hj : SectionFast π μ H J) :
    let G := sectionBackwardCurve D Q z (q.effective π L) H
    Tendsto (fun n => ∫ ζ, (q.value π z L (J n ζ) (directHistory z F n ζ) -
      sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ)^2
        ∂directLaw π μ n) atTop (𝓝 0) :=
  S.coordinate_projection hH hL h0 bL hp q hm hj

theorem deterministic_moments (hH : 0 ≤ H)
    (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hg : Measurable g) (bg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    let T := fun (a : X → ℝ) n (ζ : DirectNoise X Ω n) =>
      History.total z a n (NestedSampling.completed n H) (directHistory z F n ζ)
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ζ, T f n ζ ∂directLaw π μ n) - ∫ x, f x ∂π)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * covariance (T f n) (T g n) (directLaw π μ n))
      atTop (𝓝 (sectionResponseCov π D Q z f g H)) :=
  S.total_moments hH hf bf hg bg (fun _ => measurable_const) (section_fast_deterministic π μ hH)

theorem stopped_moments (stop : SectionStop π μ z F L δ H)
    (h0 : ∀ x, 0 ≤ L x) (q r : SectionCoordinate X) :
    let law := fun I : ∀ n, History X n → ℕ =>
      SectionMoments (directLaw π μ)
        (fun n ζ => let P := directHistory z F n ζ; q.statistic z L (I n P) P)
        (fun n ζ => let P := directHistory z F n ζ; r.statistic z L (I n P) P)
        (q.centre π L) (sectionResponseCov π D Q z (q.effective π L) (r.effective π L) H)
    law (History.index z L δ) ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      law (fun n => History.deadline z L δ (b n) n) :=
  stop.joint_moments S h0 q r
end

open ParticleReview.Shared
variable {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {m : ℕ → ℕ} {T : Draws D Q z ρ ν}
    (run : SectionRun π (ρ.prod unitDraw) η D Q z (exactDraw T.d T.G))
    (stop : SectionStop π (ρ.prod unitDraw) z (exactDraw T.d T.G) L δ H)

include run stop

theorem pool_joint (ht : T.Tracks false π m L δ) (q : Fin p → SectionCoordinate X) :
    let M := sectionJointMatrix π D Q z L q H
    M.PosSemidef ∧ T.PoolJoint π m L q (History.index z L δ) M ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      T.PoolJoint π m L q (fun n => History.deadline z L δ (b n) n) M :=
  ht.joint_reports run stop q

theorem pool_moments (ht : T.Tracks true π m L δ) (h0 : ∀ x, 0 ≤ L x)
    (q r : SectionCoordinate X) :
    let C := sectionResponseCov π D Q z (q.effective π L) (r.effective π L) H
    T.PoolMoments π m L q r (History.index z L δ) C ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      T.PoolMoments π m L q r (fun n => History.deadline z L δ (b n) n) C :=
  ht.joint_moments run stop h0 q r

theorem pool_scalar (ht : T.Tracks false π m L δ) (hu : Measurable u)
    (bu : ∃ C : ℝ, ∀ x, |u x| ≤ C) :
    WeakReports π (fun n => ρ.prod (blockLaw ν (m n))) z
      (fun n => auxiliary (m n) z T.d T.g) L u δ H (∫ x, u x ∂π)
      (sectionPosteriorMean π L u) (sectionResponseVariance π D Q z u H)
      (sectionPosteriorVariance π D Q z L u H) :=
  ht.gaussian run stop hu bu

#print axioms linear
#print axioms quadratic
#print axioms posterior_diagonal
#print axioms totals
#print axioms joint
#print axioms stopped
#print axioms local_bound
#print axioms mean_square
#print axioms index_square
#print axioms deterministic_moments
#print axioms stopped_moments
#print axioms pool_joint
#print axioms pool_moments
#print axioms pool_scalar
end SectionJointTargets
