module

public import ParticleGrowingChild
import all ConditionalBirth

/-! # Averaging over all N−K survivor labels

G2T.3 uses a uniform label, so that copies contribute with their
multiplicities. No regularity of the positions or tie restriction is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling NestedSampling.ProofPlan EvidenceBounds
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n)

theorem prediction_eq_average (X : Label n → Point d) (o : OrderCode n)
    {f : Point d → ℝ} (hf : BB f) :
    prediction S k X o f =
      (∑ i, refreshProduct M S.moves (cut M k X o) f (X (survivor M k X o i))) /
        (↑(n-k.val : ℕ) + 1 : ℝ) := by
  obtain ⟨C,hb⟩ := hf.bound
  have hm : Measurable (fun u => f (draw S k X o u)) := hf.meas.comp (measurable_draw_block S k X o)
  rw [prediction_eq_integral S k X o hf.meas,
    integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun _ => hb _)),
    integral_uniform_seed]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    S.integral_walk (cut M k X o) (X (survivor M k X o i)) f hf.meas hb

end ParticleReview.Growing
