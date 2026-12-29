module

public import ParticleTimeTravelKernelWeak
public import ParticleTimeTravelBirth
public import ParticleTimeTravelCountRate
import all ConditionalBirth

/-! # Exceptional starting histories for a travel epoch

One bad highest site or one possible seed with enough accepted mass
of a bad record makes the epoch exceptional. All possible first
orders enter this test before the actual order is known.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

def timeTravelWeak (α : ℝ) (i n j : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | ∃ a, wideBest M n a ω j ∧ live M.toSamplerData n ω j a ∉ timeTravelH M α i}

def timeTravelPossible (α η : ℝ) (n j : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | ∃ o : OrderCode n, ∃ a : Fin (n+1),
    let X := live M.toSamplerData n ω j
    η ≤ timeTravelAccept M (X ((victim M.toSamplerData X o).succAbove a))
      (timeTravelEscape M α M.T (highest M n ω j))}

def timeTravelExceptional (α η : ℝ) (n j : ℕ) : Set (Noise M.toSamplerData n) :=
  timeTravelWeak M α M.T n j ∪ timeTravelPossible M α η n j

theorem measurable_timeTravelHighest (n j : ℕ) :
    Measurable[completedFiltration M.toSamplerData n j] (fun ω => highest M n ω j) :=
  measurable_timeEnergyMax M M.toSamplerData.likelihood_measurable n j

theorem measurable_timeTravelWeak (α : ℝ) (i n j : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n j] (timeTravelWeak M α i n j) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := completedFiltration M.toSamplerData n j
  unfold timeTravelWeak
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun a => (measurable_wideBest M n a j).inter ?_
  exact ((measurableSet_timeTravelH M α i).compl.preimage
    ((measurable_pi_apply a).comp (Rare.live_completed M.toSamplerData n j)))

theorem measurable_timeTravelPossible (α η : ℝ) (n j : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n j] (timeTravelPossible M α η n j) := by
  let D := M.toSamplerData
  let : MeasurableSpace (Noise D n) := completedFiltration D n j
  let X (ω : Noise D n) := live D n ω j
  have hX : Measurable X := Rare.live_completed D n j
  unfold timeTravelPossible
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun o => MeasurableSet.iUnion fun a => ?_
  have hv : Measurable (fun ω => victim D (X ω) o) :=
    (measurable_victim D n).comp (hX.prodMk measurable_const)
  have hs : Measurable (fun ω => (victim D (X ω) o).succAbove a) :=
    (measurable_of_countable (fun b : Label n => b.succAbove a)).comp hv
  have hx := measurable_select hX hs
  have hb : Measurable (fun ω => highest M n ω j) := measurable_timeTravelHighest M n j
  have h := (measurable_timeTravelEscape M α M.T).comp (hx.prodMk hb)
  simp only [Function.comp_def] at h
  exact measurableSet_le measurable_const h

theorem measurable_timeTravelExceptional (α η : ℝ) (n j : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n j] (timeTravelExceptional M α η n j) :=
  (measurable_timeTravelWeak M α M.T n j).union (measurable_timeTravelPossible M α η n j)

/-- At an ordinary start, all highest labels are eligible and the
bad-record mass bound holds for every possible order and seed code. -/
theorem time_travel_ordinary {α η : ℝ} {n j : ℕ} {ω : Noise M.toSamplerData n}
    (h : ω ∉ timeTravelExceptional M α η n j) :
    (∀ i, wideBest M n i ω j → live M.toSamplerData n ω j i ∈ timeTravelH M α M.T) ∧
    (∀ (o : OrderCode n) (a : Fin (n+1)), let X := live M.toSamplerData n ω j
      timeTravelAccept M (X ((victim M.toSamplerData X o).succAbove a))
        (timeTravelEscape M α M.T (highest M n ω j)) ≤ η) := by
  refine ⟨fun i hi => by_contra fun he => h (Or.inl ⟨i,hi,he⟩),?_⟩
  intro o a X
  exact le_of_not_gt fun he => h (Or.inr ⟨o,a,he.le⟩)

end ParticleReview.Shrinking
