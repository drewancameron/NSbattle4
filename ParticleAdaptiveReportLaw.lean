module

public import ParticleAdaptiveReport
public import ParticleAdaptivePhysicalEval
public import ParticleAdaptiveReportScale

/-! # One Gaussian law for physical observations and capped threshold reports

The continuous path law is the one for the auxiliary physical tests.
Each report uses its own deterministic evaluation time and coefficient.
The original report vector uses a single run, with no conditioning on success. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {H c C κ : ℝ} {F : Fin a → AdaptiveReport d H}
    {Q : ProbabilityMeasure (LimitPaths H (Fin a))}

/-- The contrast formula includes singular covariance and zero variance. -/
structure AdaptiveReportLaw (M : Model d) (c C κ : ℝ) (F : Fin a → AdaptiveReport d H)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop where
  physical : PhysicalEvaluations M c C κ (fun i => (F i).test M) Q
  mean : ∀ i, (∫ w, AdaptiveReport.evaluation F w i ∂Q.toMeasure) = 0
  second : ∀ i j, (∫ w, AdaptiveReport.evaluation F w i *
    AdaptiveReport.evaluation F w j ∂Q.toMeasure) = (F i).cov M c C κ (F j)
  gaussian : ∀ b : Fin a → ℝ,
    let v := ∑ i, ∑ j, b i * b j * (F i).cov M c C κ (F j)
    0 ≤ v ∧ Q.toMeasure.map (fun w => ∑ i, b i * AdaptiveReport.evaluation F w i) =
      gaussianReal 0 v.toNNReal

theorem adaptiveReportLaw_of_physical
    (h : PhysicalEvaluations M c C κ (fun i => (F i).test M) Q) :
    AdaptiveReportLaw M c C κ F Q := by
  have hz (i) : (∫ w, w (F i).time i ∂Q.toMeasure) = 0 := by
    simpa only [pathValue,dite_eq_left (F i).time.2] using h.mean (F i).time i
  refine ⟨h,?_,?_,?_⟩
  · intro i
    rw [show (fun w => AdaptiveReport.evaluation F w i) =
      (fun w => (F i).coeff * w (F i).time i) from rfl,integral_const_mul,hz,mul_zero]
  · intro i j
    have hcov := h.covariance (F i).time (F j).time i j
    simp only [covEntry,pathValue,dite_eq_left (F i).time.2,dite_eq_left (F j).time.2,
      hz,zero_mul,sub_zero] at hcov
    simp only [AdaptiveReport.evaluation,AdaptiveReport.cov, mul_mul_mul_comm
      (F i).coeff _ (F j).coeff _,integral_const_mul,hcov]
  · intro b v
    let b' := fun i => b i * (F i).coeff
    have hq := h.gaussian a (fun i => (F i).time) id b'
    have he : v = ∑ i, ∑ j, b' i * b' j *
        physicalCov M c C κ (F i).time ((F i).test M) (F j).time ((F j).test M) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold AdaptiveReport.cov
      dsimp only [b']
      ring
    rw [he]
    simpa only [id_eq,b',AdaptiveReport.evaluation,mul_assoc] using hq

namespace AdaptiveRule

structure ReportCLT (S : AdaptiveRule M) (c C κ : ℝ) (F : Fin a → AdaptiveReport d H)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop where
  physical : S.PhysicalPathCLT c C κ (fun i => (F i).test M) Q
  joint : TendstoInDistribution (fun n ω i => S.reportValue (F i) n ω) atTop
    (AdaptiveReport.evaluation F) (runLaw M.toSamplerData) Q.toMeasure
  moments : ReportMoments M (fun n ω i => S.reportValue (F i) n ω)
    (AdaptiveReport.evaluation F) Q.toMeasure
  scale : ReportScale M (fun n ω i => S.reportStatistic (F i) n ω)
    (fun i => (F i).centre M) (fun i j => (F i).cov M c C κ (F j))

variable (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
include hc hcC hS

theorem reportCLT_of_physical (F : Fin a → AdaptiveReport d H)
    (hL : AdaptiveReportLaw M c C κ F Q)
    (hp : S.PhysicalPathCLT c C κ (fun i => (F i).test M) Q)
    (he : TendstoInDistribution
      (fun n ω i => S.physicalValue (fun j => (F j).test M) n ω (F i).time i) atTop
      (fun w i => w (F i).time i) (runLaw M.toSamplerData) Q.toMeasure) :
    S.ReportCLT c C κ F Q := by
  let G := fun i => (F i).test M
  let g := fun x : Fin a → ℝ => fun i => (F i).coeff * x i
  let X := fun n ω i => S.reportValue (F i) n ω
  let Y := fun n ω i => (F i).coeff * S.physicalValue G n ω (F i).time i
  let E := fun i n ω => |X n ω i - Y n ω i|
  have hg : Continuous g := continuous_pi fun i => continuous_const.mul (continuous_apply i)
  have hx (n i) : Measurable (fun ω => X n ω i) := S.measurable_reportValue (F i) n
  have hy (n i) : Measurable (fun ω => Y n ω i) :=
    (S.measurable_physicalValue G n (F i).time i).const_mul _
  have hE : RowL2 M (fun n ω => ∑ i, E i n ω) :=
    RowL2.sum Finset.univ (X := E) fun i => (S.reportValue_comparison κ hc hcC hS (F i)).abs
  have hd : TendstoInDistribution X atTop (AdaptiveReport.evaluation F)
      (runLaw M.toSamplerData) Q.toMeasure := by
    apply perturbation_of_row_L2 (Y := Y) (he.continuous_comp hg)
      (fun n => Measurable.of_eval (hx n)) (fun n => Measurable.of_eval (hy n))
      (fun n => Finset.measurable_sum _ fun i _ => ((hx n i).sub (hy n i)).norm) hE.1 hE.2
    intro n ω
    have hn (i) : 0 ≤ E i n ω := abs_nonneg _
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hn i)).mpr fun i =>
      Finset.single_le_sum (f := fun j => E j n ω) (fun j _ => hn j) (Finset.mem_univ i)
  have hm := reportMoments_of_clt hd hx (fun i => S.reportValue_moments κ hc hcC hS (F i))
  exact ⟨hp,hd,hm,reportScale_of_moments (M := M)
    (fun n ω i => S.reportStatistic (F i) n ω) (fun i => (F i).centre M)
    (AdaptiveReport.evaluation F) _ hm hL.mean hL.second⟩

end AdaptiveRule

/-- A1 on both adaptive rows. One path law supplies all four capped strict
reports jointly with any physical observations, including repeated coordinates.
The distributional and moment limits concern the given finite list. -/
theorem commonGaussianReportLaw_with_moments (M : Model d) (hc : 0 < c)
    (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) (F : Fin a → AdaptiveReport d H) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      AdaptiveReportLaw M c C κ F Q ∧
      ∀ S : AdaptiveRule M, S = clippedRule M c C κ ∨ S = oracleRule M c C κ →
        S.ReportCLT c C κ F Q := by
  obtain ⟨Q,hL,both⟩ := commonGaussianPhysicalEvaluations M hc hcC κ hH (fun i => (F i).test M)
  have h := adaptiveReportLaw_of_physical (F := F) hL
  refine ⟨Q,h,fun S hS => ?_⟩
  obtain ⟨hp,he⟩ := both S hS
  exact S.reportCLT_of_physical κ hc hcC hS F h hp (he fun i => (F i).time)

end ParticleReview
