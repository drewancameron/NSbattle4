module

public import ParticleTimeTravelMotionVisit
public import ParticleTimeTravelMotionBound
public import ParticleTimeTravelClean

/-! # Simultaneous target avoidance and bounded travel on ordinary epochs -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem time_motion_tail (n j k : ℕ) (R : ℝ) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A) :
    (runLaw M.toSamplerData n).real (A ∩ {ω | R < timeMotion M n j k ω}) ≤
      population n * exp (2*timeMotionCost M*k/population n) * exp (-R) *
        (runLaw M.toSamplerData n).real A := by
  let P := runLaw M.toSamplerData n
  let Z := fun ω => exp (timeMotion M n j k ω)
  have hm : MeasurableSet A := (completedFiltration M.toSamplerData n).le _ _ hA
  have he : exp R * P.real {ω | exp R ≤ A.indicator Z ω} ≤ ∫ ω in A, Z ω ∂P := by
    rw [← integral_indicator hm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω =>
      indicator_nonneg (fun _ _ => (exp_pos _).le) ω)
      ((integrable_exp_timeMotion M n j k).indicator hm) _
  rw [mul_right_comm _ (exp (-R)),exp_neg,← div_eq_mul_inv,le_div_iff₀' (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos _).le).trans
    (he.trans (time_motion_bound M n j k A hA))
  rintro ω ⟨hw,h⟩
  change exp R ≤ A.indicator Z ω
  rw [indicator_of_mem hw]
  exact exp_le_exp.mpr (le_of_lt h)

/-- The ordinary event may be any past event excluding exceptional
starts. The bound is uniform in its history and in the epoch length. -/
theorem time_travel_motion_ordinary :
    ∃ C c b : ℝ, 0 < C ∧ 0 < c ∧ 0 < b ∧ ∀ {R η : ℝ}, 0 ≤ R → 0 ≤ η →
      ∀ (α : ℝ) (n j k : ℕ) (A : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n j] A →
      Disjoint A (timeTravelExceptional M α η n j) →
      (runLaw M.toSamplerData n).real
        (A ∩ (timeTravelClean M α n j k ∩ {ω | timeMotion M n j k ω ≤ R})ᶜ) ≤
      (2*population n*exp (C*k/population n)*(exp (-R)+c*exp (b*R^2)*η) +
        population n * exp (2*timeMotionCost M*k/population n)*exp (-R)) *
          (runLaw M.toSamplerData n).real A := by
  obtain ⟨C,c,b,hC,hc,hb,h⟩ := time_motion_visit M
  refine ⟨C,c,b,hC,hc,hb,?_⟩
  intro R η hR hη α n j k A hA ho
  have hv := h R η hR hη n j k _ (measurable_timeTravelBad M α n j) A hA (by
    intro ω hw o a X r
    refine ⟨?_,(time_travel_ordinary M (disjoint_left.mp ho hw)).2 o a⟩
    intro hg
    exact hg.1.not_ge (Finset.le_sup' (fun i => M.likelihood (X i))
      (Finset.mem_univ ((victim M.toSamplerData X o).succAbove a))))
  rw [add_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    (add_le_add hv (time_motion_tail M n j k R A hA)))
  rintro ω ⟨hw,he⟩
  by_cases ht : timeMotion M n j k ω ≤ R
  · refine Or.inl ⟨hw,?_⟩
    by_contra h'
    exact he ⟨fun i hi hy => h' ⟨i,hi,hy⟩,ht⟩
  exact Or.inr ⟨hw,lt_of_not_ge ht⟩

end ParticleReview.Shrinking
