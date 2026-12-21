module
public import ParticleG4DifferentHit
public import RefreshGaussianRows
public import Solution
public import Mathlib.LinearAlgebra.Matrix.Rank
import RefreshBackwardGaussian
import MovingCutTimeModulus

/-! # G4. The rank-two shell correction at positive deterministic time

For the physical Gaussian walk the live projection uses the shell trace.
Centring by the constrained mean for the distinct-founder calculation leaves
two outer products. The result applies to every pair of base tests. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d m l : ℕ} (M : Model d) {t : ℝ}

def shellCorrection (t : ℝ) (f g : Point d → ℝ) :=
  let K F G := cutCovariance (RefreshSchedule.gaussian M) t F t G
  let e : Point d → ℝ := fun _ => 1
  let x F := fluidLiveMean M t F
  let y F := tau M (r t) F
  (x f - y f) * (K e g - y g * K e e) + (K f e - x f * K e e) * (x g - y g)

theorem shellCorrection_rank (t : ℝ) (F : Fin l → Point d → ℝ) :
    Matrix.rank (fun i j => shellCorrection M t (F i) (F j) : Matrix (Fin l) (Fin l) ℝ) ≤ 2 := by
  let K f g := cutCovariance (RefreshSchedule.gaussian M) t f t g
  let e : Point d → ℝ := fun _ => 1
  let x i := fluidLiveMean M t (F i)
  let y i := tau M (r t) (F i)
  let A : Matrix (Fin l) (Fin 2) ℝ := fun i => ![x i - y i, K (F i) e - x i * K e e]
  let B : Matrix (Fin 2) (Fin l) ℝ := fun j i => ![K e (F i) - y i * K e e, x i - y i] j
  have he : (fun i j => shellCorrection M t (F i) (F j) : Matrix (Fin l) (Fin l) ℝ) = A * B := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    rfl
  rw [he]
  exact (Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans_eq (Fintype.card_fin 2))

private theorem gaussian_live_cov (F : Tests M m l) (ht : 0 ≤ t) (i j : Fin l) :
    Tendsto (fun n => population n *
      covariance (fun ω => (RefreshSchedule.gaussian M).liveMean n ω (completed n t) (F.base i))
        (fun ω => (RefreshSchedule.gaussian M).liveMean n ω (completed n t) (F.base j))
        (runLaw M.toSamplerData n)) atTop (𝓝 (limitCov M F t (.live i) t (.live j))) := by
  obtain ⟨_,_,_,_,_,hobs,_⟩ := generalJointCLT M F t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hobs.covariance ε hε] with n hn
  have hL (a : Fin l) :
      MemLp (fun ω => (RefreshSchedule.gaussian M).liveMean n ω (completed n t) (F.base a))
        2 (runLaw M.toSamplerData n) := by
    obtain ⟨C,hC⟩ := F.bounded_base a
    exact .of_bound (measurable_scheduled_liveMean _ (F.continuous_base a).measurable n _).aestronglyMeasurable
      C (ae_of_all _ fun ω => abs_liveMean _ hC n ω _)
  rw [Real.dist_eq,covariance_eq_sub (hL i) (hL j)]
  simp only [RefreshSchedule.gaussian_liveMean]
  exact hn ⟨t,ht,le_rfl⟩ ⟨t,ht,le_rfl⟩ (.live i) (.live j)

private theorem cut_gaussian {f g : Point d → ℝ} {C D : ℝ} (t : ℝ)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    cutCovariance (RefreshSchedule.gaussian M) t f t g =
      xiCov M t (cutTest M (r t) f) t (cutTest M (r t) g) := by
  obtain ⟨h₁,b₁⟩ := movingCut_test_bound M hf bf (r t)
  obtain ⟨h₂,b₂⟩ := movingCut_test_bound M hg bg (r t)
  rw [cutCovariance,RefreshSchedule.gaussian_moves]
  exact refreshXiCov_gaussian_eq_xiCov M _ _ _ _ h₁ h₂ b₁ b₂

theorem differentCov_gaussian (F : Tests M m l) (ht : 0 < t) (i j : Fin l) :
    Tendsto (fun n => population n *
      differentCov (RefreshSchedule.gaussian M) (fun _ _ => t) (F.base i) (F.base j) n)
      atTop (𝓝 (shellCorrection M t (F.base i) (F.base j))) := by
  have hf := (F.continuous_base i).measurable
  have hg := (F.continuous_base j).measurable
  obtain ⟨C,bf⟩ := F.bounded_base i
  obtain ⟨D,bg⟩ := F.bounded_base j
  have b1 (_ : Point d) : |(1:ℝ)| ≤ 1 := by norm_num
  have hr := RefreshSchedule.gaussian_reversible M
  have h := differentCov_fixed _ hr ht.le hf hg bf bg (gaussian_live_cov M F ht.le i j)
  rw [← centeredCutEntry_eq _ hr ht.le hf hg bf bg] at h
  have he : shellCorrection M t (F.base i) (F.base j) =
      limitCov M F t (.live i) t (.live j) -
        centeredCutEntry (RefreshSchedule.gaussian M) t (F.base i) (F.base j) := by
    simp only [limitCov,projectField,liveProjection,ite_eq_right ht.ne',centeredCutEntry,
      shellCorrection,cut_gaussian M t hf hg bf bg,cut_gaussian M t hf measurable_const bf b1,
      cut_gaussian M t measurable_const hg b1 bg,
      cut_gaussian M t measurable_const measurable_const b1 b1]
    ring
  rw [he]
  exact h

end ParticleReview
