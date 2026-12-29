module

public import ParticleWideInflow
public import ParticleWideMean
public import ParticleGrowingError

/-! # The signed strip remaining in the short-time drift

G4.25 and G4.43–45 permit replacing the empirical term by its
deterministic endpoint version at cost C tⱼ + ε in mean. Keep
the random endpoints of the signed prior integral. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling EvidenceBounds
open scoped Topology
namespace ParticleReview.Growing.Wide
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

def endpoint (k : Width n) (j : ℕ) (f : Point d → ℝ) : Point d → ℝ :=
  let a := r (time k (j+1))
  cutTest M a (refreshProduct M S.moves a f)

theorem endpoint_properties (k : Width n) (j : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) :
    Measurable (endpoint S k j f) ∧ ∀ x, |endpoint S k j f x| ≤ 1 := by
  let a := r (time k (j+1))
  constructor
  · exact (measurable_refreshProduct M S.moves S.markov_moves a hf).indicator
      (measurableSet_lt M.measurable_mass measurable_const)
  intro x
  simp only [endpoint,cutTest]
  split
  · exact abs_refreshProduct_le M S.moves S.markov_moves a bf x
  · simp

theorem endpoint_one (k : Width n) (j : ℕ) :
    endpoint S k j (fun _ => 1) = cutTest M (r (time k (j+1))) (fun _ => 1) := by
  have h (a) : refreshProduct M S.moves a (fun _ => 1) = fun _ => 1 := by
    funext x
    rw [← S.integral_walk a x (fun _ => 1) measurable_const (B := 1) (fun _ => by simp)]
    simp
  simp [endpoint,h]

theorem drift_one (k : Width n) (j : ℕ) (ω : Noise M k) :
    predictiveDrift S k ω j (fun _ => 1) = 0 := by
  rw [predictiveDrift, fluidLiveMean_one M (time_nonneg _ _)]
  simp [prediction]

def scaledStrip (k : Width n) (j : ℕ) (f : Point d → ℝ) (ω : Noise M k) : ℝ :=
  Real.sqrt (population n) * priorShift M k j (threshold S k ω j) f

theorem drift_gap (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop, ∀ j, time (K n) j ≤ 1 →
        ∃ W : Noise M (K n) → ℝ, Integrable W (runLaw M (K n)) ∧
          (∫ ω, W ω ∂runLaw M (K n)) ≤ C * time (K n) j + ε ∧
          ∀ ω, |(1 - fraction (K n)) * predictiveDrift S (K n) ω j f -
            (centeredRecord S (K n) ω j (endpoint S (K n) j f) + scaledStrip S (K n) j f ω)| ≤ W ω := by
  obtain ⟨C,hC,h⟩ := inflow_gap S K hp hrev
  refine ⟨C,hC,?_⟩
  intro f hf bf ε hε
  have hhalf := hp.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [drift_approximation S hrev K hhalf zero_le_one (half_pos hε),
    h hf bf (half_pos hε)] with n hn hn' j hj
  obtain ⟨U,_,mu,lu,hu⟩ := hn
  obtain ⟨V,iv,lv,hv⟩ := hn' j hj
  have iu := mu.integrable (by norm_num)
  refine ⟨fun ω => U ω + V ω,iu.add iv,?_,?_⟩
  · have hu' := (le_abs_self _).trans ((abs_setIntegral_le_two mu univ).trans lu.le)
    rw [Measure.restrict_univ] at hu'
    rw [integral_add iu iv]
    linarith only [hu',lv]
  intro ω
  have h₁ := abs_le.mp (hu ω j hj f hf bf)
  have h₂ := abs_le.mp (hv ω)
  unfold endpoint scaledStrip
  dsimp only
  exact abs_le.mpr (by constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2])

end ParticleReview.Growing.Wide
