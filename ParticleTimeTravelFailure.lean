module

public import ParticleTimeTravelGood
public import ParticleTimeTravelSecond
public import ParticleTimeTravelMotionOrdinary
public import ParticleTimeTravelErrors

/-! # Probability of failing to separate every surviving family -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n : ℕ}

open Real Filter

theorem time_travel_failure {R η v : ℝ}
    (hα : 0 < 1/log (population n)) (h1 : 1/log (population n) ≤ 1)
    (hR : 0 ≤ R) (ht : M.proposal.real {g | R ≤ ‖g‖} ≤ (1/log (population n))/4)
    (j : ℕ) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (ho : Disjoint A (timeTravelExceptional M (1/log (population n)) η n j))
    (hm : (runLaw M.toSamplerData n).real
      (A ∩ (timeTravelClean M (1/log (population n)) n j (2*timeTravelHalf M.T n) ∩
        {ω | timeMotion M n j (2*timeTravelHalf M.T n) ω ≤ R})ᶜ) ≤
      v * (runLaw M.toSamplerData n).real A) :
    let N := population n
    let α := 1/log N
    let ε := α/(4*timeTravelPeak M)
    (runLaw M.toSamplerData n).real
      (A ∩ (timeTravelGood M α R ε n (timeTravelHalf M.T n) j)ᶜ) ≤
      (v+N*exp (-(log N)^2/3)+N^2*exp (-(log N)^2/6))*(runLaw M.toSamplerData n).real A := by
  intro N α ε
  let B := timeTravelHalf M.T n
  let P := runLaw M.toSamplerData n
  have hN : 0 < N := by unfold N population; positivity
  have hf := time_travel_count_first P (time_travel_first M hα h1 j B hA ho)
  have hf' := hf.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (show A ∩ timeTravelClean M α n j 0 ∩ (timeTravelFirst M n j 0)ᶜ ⊆ A from
      fun _ hw => hw.1.1)) (by unfold population; positivity))
  have hs := time_travel_count_families P (U := A)
    (D := fun i t => A ∩ timeTravelRunning M α R ε n j B i t)
    (fun _ => inter_subset_left) (time_travel_second M hα h1 hR ht j B hA ho)
  rw [add_mul,add_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add hm hf')) hs))
  rintro ω ⟨ha,hg⟩
  by_cases hc : ω ∈ timeTravelClean M α n j (2*B) ∩ {w | timeMotion M n j (2*B) w ≤ R}
  · by_cases h : ω ∈ timeTravelFirst M n j B
    · right
      have hr : ω ∈ ⋃ i, timeTravelRunning M α R ε n j B i B :=
        by_contra fun hn => hg ⟨⟨h,hc.1⟩,hc.2,hn⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hr
      exact mem_iUnion.mpr ⟨i,ha,hi⟩
    · exact Or.inl (Or.inr ⟨⟨ha,timeTravelClean_anti M α n j (by omega : B ≤ 2*B) hc.1⟩,h⟩)
  exact Or.inl (Or.inl ⟨ha,hc⟩)

theorem time_travel_ordinary_bounds :
    ∀ᶠ n in atTop, let N := population n
      let α := 1/log N
      let R := timeTravelRadius M.T n
      let B := timeTravelHalf M.T n
      let ε := α/(4*timeTravelPeak M)
      0 < α ∧ 0 < R ∧ N * exp (2*timeMotionCost M*(2*B : ℕ)/N) ≤ exp R ∧
      M.proposal.real {g | R ≤ ‖g‖} ≤ α/4 ∧
      ∀ (j : ℕ) (A : Set (Noise M.toSamplerData n)),
        MeasurableSet[completedFiltration M.toSamplerData n j] A →
        Disjoint A (timeTravelExceptional M α (exp (-N)) n j) →
        (exp 1-1) * (runLaw M.toSamplerData n).real
          (A ∩ (timeTravelGood M α R ε n B j)ᶜ) ≤
        (exp (1/4)-1) * (runLaw M.toSamplerData n).real A := by
  obtain ⟨C,c,b,hC,hc,hb,h⟩ := time_travel_motion_ordinary M
  filter_upwards [time_travel_log_large 1,time_travel_errors M hC hc hb] with n hl he
  intro N α R B ε
  have ha : 0 < α := by unfold α N; positivity
  have h1 : α ≤ 1 := (div_le_one (zero_lt_one.trans_le hl)).mpr hl
  have hR : 0 < R := by unfold R timeTravelRadius; positivity
  obtain ⟨hd,ht,hs⟩ := he
  refine ⟨ha,hR,hd,ht,?_⟩
  intro j A hA ho
  have hf := time_travel_failure M ha h1 hR.le ht j A hA ho
    (h hR.le (exp_pos _).le α n j (2*B) A hA ho)
  refine (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr (one_le_exp (by norm_num)))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs measureReal_nonneg

end ParticleReview.Shrinking
