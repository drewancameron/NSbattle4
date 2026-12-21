module

public import RefreshOperator
import all RefreshBalance

/-! # Detailed balance after lifting a transition through a conditional prior

For a target state y, D y is the conditional law of the original point
given its image y. A lifted move projects its starting point to the target,
takes one target transition, then resamples the conditional prior there.
The disintegration identity is only required as an equality of joint laws. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling
variable {E : Type*} [MeasurableSpace E] {d : ℕ} (M : Model d)
  (f : Point d → E) (hf : Measurable f) (K : Kernel E E) (D : Kernel E (Point d))
  [IsMarkovKernel K] [IsMarkovKernel D]

/-- Conditional on the two target states, the original states are sampled
independently from their respective conditional priors. -/
private theorem rankLift_flow
    (hD : (M.prior.map f) ⊗ₘ D = M.prior.map (fun x => (f x,x)))
    {A B : Set (Point d)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ x in A, ((D ∘ₖ K).comap f hf) x B ∂M.prior) =
      ∫⁻ p, D p.1 A * D p.2 B ∂((M.prior.map f) ⊗ₘ K) := by
  have hpre : (fun x => (f x,x)) ⁻¹' (univ ×ˢ A) = A := by ext; simp
  have h1 : Measurable (fun p : E × Point d => (D ∘ₖ K) p.1 B) :=
    ((D ∘ₖ K).measurable_coe hB).comp measurable_fst
  have h2 : Measurable (fun p : E × E => D p.1 A * D p.2 B) :=
    ((D.measurable_coe hA).comp measurable_fst).mul ((D.measurable_coe hB).comp measurable_snd)
  calc
    _ = ∫⁻ p in univ ×ˢ A, (D ∘ₖ K) p.1 B ∂((M.prior.map f) ⊗ₘ D) := by
      rw [hD, setLIntegral_map (g := fun x => (f x,x)) (MeasurableSet.univ.prod hA) h1
        (hf.prodMk measurable_id), hpre]
      rfl
    _ = _ := by
      rw [Measure.setLIntegral_compProd h1 MeasurableSet.univ hA, Measure.restrict_univ,
        Measure.lintegral_compProd h2]
      apply lintegral_congr
      intro y
      dsimp only
      rw [lintegral_const, Measure.restrict_apply_univ, Kernel.comp_apply' D K y hB,
        lintegral_const_mul _ (D.measurable_coe hB), mul_comm]

/-- A reversible target transition lifts to a reversible transition on the
original prior, even when the measurable projection discards information. -/
theorem rankLift_reversible (hK : K.IsReversible (M.prior.map f))
    (hD : (M.prior.map f) ⊗ₘ D = M.prior.map (fun x => (f x,x))) :
    ((D ∘ₖ K).comap f hf).IsReversible M.prior := by
  intro A B hA hB
  rw [rankLift_flow M f hf K D hD hA hB, rankLift_flow M f hf K D hD hB hA]
  have hm : Measurable (fun p : E × E => D p.1 A * D p.2 B) :=
    ((D.measurable_coe hA).comp measurable_fst).mul ((D.measurable_coe hB).comp measurable_snd)
  have hswap := lintegral_map (μ := (M.prior.map f) ⊗ₘ K) hm measurable_swap
  rw [reversible_swap hK] at hswap
  exact hswap.trans (lintegral_congr fun _ => mul_comm _ _)

end NestedSampling
