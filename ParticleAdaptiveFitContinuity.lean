module

public import ParticleAdaptive
public import ParticleAdaptiveTruncation
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Target A. A common continuity estimate for all survivor fits

The empirical covariance with divisor N−1 is the raw second moment less
the outer product of the raw first moment. Encode both by one finite family
of prior-integrable tests. Uniform continuity at the compact oracle graph
gives a single tolerance across all event times and all survivor arrays,
without assuming the empirical raw covariance is invertible. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ}

abbrev FitIndex (d : ℕ) := Fin d ⊕ (Fin d × Fin d)

def fitTest : FitIndex d → Point d → ℝ
  | .inl i => fun x => x i
  | .inr (i,j) => fun x => x i * x j

theorem measurable_fitTest (a : FitIndex d) : Measurable (fitTest a) := by
  have hc i := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable
  rcases a with i | ⟨i,j⟩
  · exact hc i
  · exact (hc i).mul (hc j)

theorem integrable_fitTest (M : Model d) (a : FitIndex d) : Integrable (fitTest a) M.prior := by
  rcases a with i | ⟨i,j⟩
  · exact oraclePrior_coord M i
  · exact oraclePrior_product M i j

/-- Averaging transposed entries extends the covariance continuously to
arbitrary real moment vectors, keeping every matrix symmetric. -/
def covFromMoments (u : FitIndex d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (u (.inr (i,j)) + u (.inr (j,i)))/2 - u (.inl i) * u (.inl j)

theorem covFromMoments_hermitian (u : FitIndex d → ℝ) :
    (covFromMoments u).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [covFromMoments,Matrix.of_apply,star_trivial]
  ring

theorem covFromMoments_oracle (M : Model d) (s : ℝ) :
    covFromMoments (fun a => fluidLiveMean M s (fitTest a)) = oracleCov M s := by
  ext i j
  have he : (fun x : Point d => x j * x i) = (fun x => x i * x j) :=
    funext fun _ => mul_comm _ _
  simp only [covFromMoments,oracleCov,Matrix.of_apply,fitTest,he]
  ring

theorem covFromMoments_empirical {n : ℕ} (X : Fin (n+1) → Point d) :
    covFromMoments (fun a => (∑ j, fitTest a (X j)) / (n+1:ℝ)) = empiricalCov X := by
  ext i j
  simp only [covFromMoments,empiricalCov,Matrix.of_apply,fitTest,sub_mul,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,survivorCenter]
  simp_rw [mul_comm (X _ j) (X _ i)]
  field_simp
  ring

def fitFromMoments (c C κ : ℝ) (u : ℝ × (FitIndex d → ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (-2*u.1/d) • spectralClip c C ((κ * Real.exp (2*u.1/d)) • covFromMoments u.2)

theorem continuous_fitFromMoments (c C κ : ℝ) : Continuous (fitFromMoments (d := d) c C κ) := by
  let B (u : ℝ × (FitIndex d → ℝ)) := (κ * Real.exp (2*u.1/d)) • covFromMoments u.2
  have hb : Continuous (covFromMoments (d := d)) := by
    apply continuous_matrix
    intro i j
    simp only [covFromMoments,Matrix.of_apply]
    fun_prop
  have hB : Continuous B :=
    (show Continuous (fun u : ℝ × (FitIndex d → ℝ) => κ * Real.exp (2*u.1/d)) by fun_prop).smul
      (hb.comp continuous_snd)
  have hs (u) : (B u).IsHermitian :=
    (covFromMoments_hermitian u.2).smul (by simp [IsSelfAdjoint])
  exact (show Continuous (fun u : ℝ × (FitIndex d → ℝ) => Real.exp (-2*u.1/d)) by fun_prop).smul
    (continuous_spectralClip_comp c C hB hs)

/-- A common coordinatewise moment tolerance suffices at every point of
the oracle graph. The fitted moment vector itself can be off the graph. -/
theorem fitFromMoments_uniform (M : Model d) (H c C κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 H, ∀ u : FitIndex d → ℝ,
      (∀ a, |u a - fluidLiveMean M s (fitTest a)| ≤ δ) →
      ‖fitFromMoments c C κ (s,u) - oracleFit M c C κ s‖ < ε := by
  let G : ℝ → ℝ × (FitIndex d → ℝ) := fun s => (s,fun a => fluidLiveMean M s (fitTest a))
  have hG : Continuous G := continuous_id.prodMk (continuous_pi fun a =>
    continuous_fluidLiveMean_integrable M (measurable_fitTest a) (integrable_fitTest M a))
  have hk : IsCompact (G '' Icc 0 H) := isCompact_Icc.image hG
  have hu := hk.uniformContinuousAt_of_continuousAt (fitFromMoments c C κ)
    (fun _ _ => (continuous_fitFromMoments c C κ).continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformity_basis_dist_le.mem_iff.mp hu
  refine ⟨δ,hδ,?_⟩
  intro s hs u h
  have hv : dist (G s) (s,u) ≤ δ := by
    rw [dist_comm,Prod.dist_eq]
    exact max_le ((dist_self s).le.trans hδ.le)
      ((dist_pi_le_iff hδ.le).mpr fun a => by rw [Real.dist_eq]; exact h a)
  have ht : dist (fitFromMoments c C κ (G s)) (fitFromMoments c C κ (s,u)) < ε :=
    hd (a := (G s,(s,u))) hv ⟨s,hs,rfl⟩
  rw [dist_comm,dist_eq_norm] at ht
  simpa only [fitFromMoments,G,covFromMoments_oracle,oracleFit] using ht

theorem AdaptiveRule.clippedMatrix_eq_fitFromMoments {M : Model d} (S : AdaptiveRule M)
    (c C κ : ℝ) (n k : ℕ) (ω : Noise M.toSamplerData n) :
    clippedMatrix M c C κ k (S.live n ω k) (ω.2 k).1 = fitFromMoments c C κ
      ((k:ℝ)/population n,fun a => S.survivorMean n k ω (fitTest a)) := by
  let X := S.live n ω k
  let i := victim M.toSamplerData X (ω.2 k).1
  have h : covFromMoments (fun a => S.survivorMean n k ω (fitTest a)) =
      empiricalCov (X ∘ i.succAbove) := covFromMoments_empirical _
  rw [fitFromMoments,h]
  rfl

end ParticleReview
