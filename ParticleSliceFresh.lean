module

public import ParticleSlicePrefix
import all ParticlePlateauSequence

/-! # The fresh event is independent of past records and the current cloud

At step k the earlier records include their orders and parent slots.
Only the cloud is retained from entry k. Its order and slot are part
of the independent event still to be read.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
open NestedSampling.RankPresentation (past_map)
namespace ParticleReview.Slice
open Pool

variable {X Ω : Type}

def past (z : X → ℝ) (F : ℝ → X → Ω → X) {n : ℕ} (k : ℕ) (ζ : DirectNoise X Ω n) :=
  ((fun j : Fin k => directHistory z F n ζ j), (directHistory z F n ζ k).1)

variable [MeasurableSpace X] [MeasurableSpace Ω] {z : X → ℝ} {F : ℝ → X → Ω → X}

theorem measurable_past (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (n k : ℕ) :
    Measurable (past z F (n := n) k) := by
  have hm := measurable_directHistory hz hF n
  exact (Measurable.of_eval fun j : Fin k => hm.eval).prodMk hm.eval.fst

theorem past_fresh (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (n k : ℕ) :
    (directLaw π μ n).map (fun ζ => (past z F k ζ, ζ.2 k)) =
      ((directLaw π μ n).map (past z F k)).prod (directEventLaw μ n) := by
  let : Inhabited (DirectEvent Ω n) :=
    ⟨Classical.choice (nonempty_of_isProbabilityMeasure (directEventLaw μ n))⟩
  refine past_map (Measure.pi fun _ : Label n => π) (directEventLaw μ n) k
    (measurable_past hz hF n k) ?_
  intro x y hxy he
  have hs (j : ℕ) (hj : j ≤ k) :
      Location.pathState (directUpdate z F) x j =
      Location.pathState (directUpdate z F) y j := by
    induction j with
    | zero => exact hxy
    | succ j ih => simp only [Location.pathState,ih (by omega),he j hj]
  refine Prod.ext ?_ (hs k le_rfl)
  funext j
  simp only [past,directHistory,Location.path,hs j j.isLt.le,he j j.isLt]

end ParticleReview.Slice
