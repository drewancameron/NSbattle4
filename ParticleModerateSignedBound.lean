module

public import ParticleModerateFitLimit
public import ParticleModerateFitBound
import all ParticleLatePosteriorGram

/-! # Every finite positive moment of fitted signed covariances

One fitted diagonal dominates each cross entry in absolute value.
A common bound for both marks therefore gives a higher moment even when
the two event indices are random and different. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {f g : Point d → ℝ}
  {V t δ : ℝ} {J K : EventRule M} {Y : ∀ n, Noise M.toSamplerData n → ℝ}
  {p : ℕ}

theorem g3_cross_lp (hf : BB f) (hg : BB g)
    (h : PosteriorConsistent M (fun n ω => lateCov S f g n ω (J n ω) (K n ω)) V)
    (hp : 0 < p) :
    FitLp M (fun n ω => lateCov S f g n ω (J n ω) (K n ω)) V p := by
  obtain ⟨C,hC⟩ := gram_lp S (max hf.bound.choose hg.bound.choose) (mul_pos two_pos hp)
  refine h.lp hp ⟨C,?_⟩
  filter_upwards [hC] with n hn
  apply hn _ (h.meas n)
  intro ω
  have hu := cross_le S f g n ω (J n ω) (K n ω)
  rcases le_total (lateCov S f f n ω (J n ω) (J n ω))
      (lateCov S g g n ω (K n ω) (K n ω)) with he | he
  · exact ⟨g,K n ω,fun x => (hg.bound.choose_spec x).trans (le_max_right ..),by linarith⟩
  · exact ⟨f,J n ω,fun x => (hf.bound.choose_spec x).trans (le_max_left ..),by linarith⟩

theorem LateMarkLimits.fit_lp (h : LateMarkLimits S f Y J V) (hf : BB f)
    (hm : ∀ n, Measurable (J n)) (hp : 0 < p) :
    FitLp M (fun n ω => lateCov S f f n ω (J n ω) (J n ω)) V p :=
  g3_cross_lp hf hf ⟨fun n => measurable_g3TotalCov_at_index S hf.meas hf.meas n (hm n),h.fit⟩ hp

variable (M)

theorem g3StoppedCov_lp (hδ : 0 < δ) (ht : 0 < t)
    (heq : remainderCentre M t = δ * deadCentre M t) (hf : BB f) (hg : BB g) (hp : 0 < p) :
    FitLp M (g3StoppedCov M δ f g) (markedLimitCov M t f t g) p :=
  g3_cross_lp (S := .gaussian M) (J := fun n ω => stopIndex M.toSamplerData n ω δ)
    (K := fun n ω => stopIndex M.toSamplerData n ω δ) hf hg
    ⟨measurable_g3StoppedCov M δ hf.meas hg.meas,g3StoppedCov_consistent M hδ ht heq hf hg⟩ hp

end ParticleReview.Shrinking
