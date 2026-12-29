module

public import ParticleTimeTravelEpoch
public import ParticleTimeTravelMotionPath
public import ParticleTimeTravelExceptionalDefs
import ParticleTimeHoldPathSurvival

/-! # Constructing epochs from estimates on one deterministic block

Sample the completed filtration every 2B events. Exceptional starts
are already known at the left boundary. Only ordinary starts contribute
to the failure count, and the right boundary reveals both the good
event and the maximum ancestral travel.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The global prefix argument needs no further assumptions once the
single-block estimates and a simultaneous midpoint witness hold. -/
theorem time_travel_assemble {n B : ℕ} {δ R u γ α η : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R)
    (hD : population n * exp (2*timeMotionCost M*(2*B : ℕ)/population n) ≤ exp R)
    (G : ℕ → Set (Noise M.toSamplerData n))
    (hG : ∀ j, MeasurableSet[completedFiltration M.toSamplerData n (j+2*B)] (G j))
    (hs : ∀ (j : ℕ) (A : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n j] A →
      A ⊆ timeTravelExceptional M α η n j →
      (runLaw M.toSamplerData n).real
        (A ∩ {ω | j+2*B < stopIndex M.toSamplerData n ω δ}) ≤
        (1-γ) * (runLaw M.toSamplerData n).real A)
    (hf : ∀ (j : ℕ) (A : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n j] A →
      Disjoint A (timeTravelExceptional M α η n j) →
      (exp 1-1) * (runLaw M.toSamplerData n).real (A ∩ (G j)ᶜ) ≤
        (exp (1/4)-1) * (runLaw M.toSamplerData n).real A)
    (hg : ∀ j ω, ω ∈ G j → ∀ b : Label n,
      let c := resetFamily (.gaussian M) n ω (j+B) (j+2*B) b
      let p := live M.toSamplerData n ω (j+B) c
      ∃ y ∈ timeTravelCut M n ω (j+B), ‖y-p‖ ≤ 2*R ∧
        ∀ x ∈ timeTravelCut M n ω (j+2*B), u ≤ ‖y-x‖) :
    Nonempty (TravelEpoch M δ n (2*B) R u γ) := by
  let l := 2*B
  let E := timeTravelExceptional M α η n
  let F : Filtration ℕ (inferInstance : MeasurableSpace (Noise M.toSamplerData n)) :=
    ⟨fun i => completedFiltration M.toSamplerData n (l*i),
      fun _ _ h => (completedFiltration M.toSamplerData n).mono (Nat.mul_le_mul_left l h),
      fun i => (completedFiltration M.toSamplerData n).le (l*i)⟩
  let good := fun i => (G (l*i)).indicator (fun _ => (1:ℝ))
  let D := fun i => timeMotion M n (l*i) l
  have hE (j : ℕ) : MeasurableSet[completedFiltration M.toSamplerData n j] (E j) :=
    measurable_timeTravelExceptional M α η n j
  refine ⟨⟨F,good,D,⟨fun i => E (l*i),fun i => (G (l*i) ∪ E (l*i))ᶜ,
    fun i => time_hold_survival_measurable M n (l*i) hδ,fun i => hE _,?_,?_,
    fun i => integrable_exp_timeMotion M n (l*i) l,?_,?_,?_,?_⟩,?_⟩⟩
  · intro i
    change MeasurableSet[completedFiltration M.toSamplerData n (l*(i+1))] _
    rw [Nat.mul_succ]
    exact ((hG _).union ((completedFiltration M.toSamplerData n).mono
      (Nat.le_add_right (l*i) l) _ (hE _))).compl
  · intro i
    change Measurable[completedFiltration M.toSamplerData n (l*(i+1))] _
    rw [Nat.mul_succ]
    exact measurable_timeMotion M n (l*i) l
  · intro i ω _
    by_cases h₁ : ω ∈ G (l*i) <;> by_cases h₂ : ω ∈ E (l*i) <;>
      norm_num [good,Set.indicator,h₁,h₂]
  · intro i A hA _
    rw [Nat.mul_succ]
    exact hs (l*i) _ (hA.inter (hE _)) inter_subset_right
  · intro i A hA _
    have heq : A ∩ (G (l*i) ∪ E (l*i))ᶜ = (A ∩ (E (l*i))ᶜ) ∩ (G (l*i))ᶜ := by
      ext ω
      simp only [mem_inter_iff,mem_compl_iff,mem_union]
      tauto
    rw [heq]
    exact (hf (l*i) _ (hA.inter (hE _).compl)
      (Set.disjoint_left.mpr fun _ h h' => h.2 h')).trans
        (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left)
          (sub_nonneg.mpr (one_le_exp (by norm_num))))
  · intro i A hA _
    exact (time_motion_bound M n (l*i) l A hA).trans
      (mul_le_mul_of_nonneg_right hD measureReal_nonneg)
  · refine ae_of_all _ fun ω i _ => ⟨indicator_nonneg (fun _ _ => zero_le_one) _,
      timeMotion_nonneg M n (l*i) l ω,?_⟩
    refine time_travel_step_of_motion M ω (m := B) (by omega) hR ?_
    intro hp b
    have h : ω ∈ G (l*i) := by
      by_contra h
      simp [good,h] at hp
    change ∃ y ∈ timeTravelCut M n ω (l*i+B),
      ‖y-live M.toSamplerData n ω (l*i+B)
        (resetFamily (.gaussian M) n ω (l*i+B) (l*(i+1)) b)‖ ≤ 2*R ∧
      ∀ x ∈ timeTravelCut M n ω (l*(i+1)), u*good i ω ≤ ‖y-x‖
    rw [Nat.mul_succ,show good i ω = 1 from indicator_of_mem h _,mul_one]
    exact hg (l*i) ω h b

end ParticleReview.Shrinking
