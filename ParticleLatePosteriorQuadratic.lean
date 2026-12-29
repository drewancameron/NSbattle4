module

public import ParticleLatePosteriorJoint
public import ParticleLatePositiveIff

/-! # Positivity criterion for mixed posterior contrasts

The limiting quadratic form equals the limiting total variance of
one influence mark. Consequently prior nonconstancy suffices even
when the actual coordinates use different terminal indices.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d p : ℕ} (M : Model d) {F : Fin p → Point d → ℝ}

theorem latePosteriorQuadratic_limit (hf : ∀ i, BB (F i)) (c : Fin p → ℝ) :
    let K := lateMatrix (.gaussian M) (fun i => posteriorInfluence M (F i))
    Tendsto (fun l : ℕ => scheduledTotalVariance (.gaussian M) l
      (posteriorInfluence M (fun x => ∑ i, c i * F i x))) atTop
        (𝓝 (∑ i, ∑ j, c i * c j * K i j)) := by
  let k : EventRule M := fun n _ => completed n n
  have hm : ∀ n, Measurable (k n) := fun _ => measurable_const
  have hl (l : ℕ) : ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω := by
    filter_upwards [eventually_ge_atTop l] with n hn
    exact fun _ => Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn)
      (by unfold population; positivity))
  let g := fun i => posteriorInfluence M (F i)
  have hg (i) := posteriorInfluence_bb M (hf i).meas (hf i).bound.choose_spec
  let X := fun n ω i => gridTotal (.gaussian M) (g i) n ω (k n ω)
  have hx (i) : LateApprox (.gaussian M) (g i) (fun n ω => X n ω i) :=
    (gaussian_uniformLate M (hg i).meas (hg i).bound.choose_spec).index
      (hg i).meas (hg i).bound.choose_spec hm hl
  rw [posteriorInfluence_sum M hf c]
  exact (lateContrast (V := X) (RefreshSchedule.gaussian_reversible M) hg hx c hm hl).limit

theorem latePosteriorQuadratic_pos_iff (hf : ∀ i, BB (F i)) (c : Fin p → ℝ) :
    let K := lateMatrix (.gaussian M) (fun i => posteriorInfluence M (F i))
    0 < (∑ i, ∑ j, c i * c j * K i j) ↔
      ¬ ∃ a : ℝ, (fun x => ∑ i, c i * F i x) =ᵐ[M.prior] fun _ => a :=
  latePosteriorVariance_pos_iff M (posteriorContrast_bb hf c) (latePosteriorQuadratic_limit M hf c)

theorem latePosteriorQuadratic_pos (hf : ∀ i, BB (F i)) (c : Fin p → ℝ)
    (hn : ¬ ∃ a : ℝ, (fun x => ∑ i, c i * F i x) =ᵐ[M.prior] fun _ => a) :
    let K := lateMatrix (.gaussian M) (fun i => posteriorInfluence M (F i))
    0 < ∑ i, ∑ j, c i * c j * K i j :=
  (latePosteriorQuadratic_pos_iff M hf c).mpr hn

end ParticleReview.Shrinking
