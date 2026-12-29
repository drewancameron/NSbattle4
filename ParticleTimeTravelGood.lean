module

public import ParticleTimeTravelSecondDefs

/-! # A single event giving witnesses for every terminal family -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n : ℕ}

def timeTravelGood (α R ε : ℝ) (n B j : ℕ) : Set (Noise M.toSamplerData n) :=
  (timeTravelFirst M n j B ∩ timeTravelClean M α n j (2*B)) ∩
  ({ω | timeMotion M n j (2*B) ω ≤ R} ∩
    (⋃ i, timeTravelRunning M α R ε n j B i B)ᶜ)

theorem measurable_timeTravelGood (α R ε : ℝ) (n B j : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n (j+2*B)]
      (timeTravelGood M α R ε n B j) := by
  have hf := (completedFiltration M.toSamplerData n).mono
    (show j+B ≤ j+2*B by omega) _ (measurable_timeTravelFirst M n j B)
  refine (hf.inter (measurable_timeTravelClean M α n j (2*B))).inter
    ((measurableSet_le (measurable_timeMotion M n j (2*B)) measurable_const).inter
      (MeasurableSet.iUnion fun i => ?_).compl)
  rw [two_mul,← add_assoc]
  exact measurable_timeTravelRunning M α R ε n j B i B

theorem time_travel_good :
    ∃ C : ℝ, 0 < C ∧ ∀ {α R : ℝ}, 0 < α → 0 < R →
      M.proposal.real {g | R ≤ ‖g‖} ≤ α/4 →
      ∀ (n B j : ℕ) (ω : Noise M.toSamplerData n),
      let ε := α/(4*timeTravelPeak M)
      ω ∈ timeTravelGood M α R ε n B j → ∀ b : Label n,
      let c := resetFamily (.gaussian M) n ω (j+B) (j+2*B) b
      let p := live M.toSamplerData n ω (j+B) c
      ∃ y ∈ timeTravelCut M n ω (j+B), ‖y-p‖ ≤ 2*R ∧
        ∀ x ∈ timeTravelCut M n ω (j+2*B), ε/(2*C*R^(d-1)) ≤ ‖y-x‖ := by
  obtain ⟨C,hC,h⟩ := time_travel_midpoint M
  refine ⟨C,hC,?_⟩
  intro α R hα hR ht n B j ω ε hw b i p
  obtain ⟨⟨hf,hc⟩,hm,hr⟩ := hw
  have he : 0 < ε := by have := timeTravelPeak_pos M; unfold ε; positivity
  have hi := time_travel_strict M (timeTravelClean_anti M α n j (by omega : B ≤ 2*B) hc) i (hf i)
  apply h hR he n ω (j+B) (j+2*B) i (time_travel_strip_ready M hα hR.le ht _ ω i hi)
  apply le_of_not_gt
  intro hq
  apply hr
  refine mem_iUnion.mpr ⟨i,⟨hf,?_,?_⟩,⟨b,?_⟩,?_⟩
  · rwa [← two_mul]
  · rwa [← two_mul]
  · rw [add_assoc,← two_mul]
  · rwa [add_assoc,← two_mul]

end ParticleReview.Shrinking
