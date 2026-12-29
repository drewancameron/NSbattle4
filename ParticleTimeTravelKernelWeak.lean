module

public import ParticleTimeTravelKernelForce
import all KernelComparison
import MassGeometry

/-! # Descending through the complements of the improvement sets

A site outside H (i+1) either has little improving mass or can reach
a strictly better site outside H i. In the first case, after agreement
at this location the probability of retaining agreement is high.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {α : ℝ} {i : ℕ} {x : Point d}

/-- Unrestricted accepted mass of strict improvements. -/
def timeTravelImprove (x : Point d) : ℝ :=
  timeTravelAccept M x {y | M.likelihood x < M.likelihood y}

/-- Strict records above a given score which miss the improvement set. -/
def timeTravelEscape (α : ℝ) (i : ℕ) (c : ℝ) : Set (Point d) :=
  {y | c < M.likelihood y ∧ y ∉ timeTravelH M α i}

theorem measurable_timeTravelImprove : Measurable (timeTravelImprove M) := by
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  exact measurable_timeTravelAccept M (X := id)
    (U := fun x => {y | M.likelihood x < M.likelihood y}) measurable_id
    (measurableSet_lt (hL.comp measurable_fst) (hL.comp measurable_snd))

theorem measurableSet_timeTravelEscape (α : ℝ) (i : ℕ) (c : ℝ) :
    MeasurableSet (timeTravelEscape M α i c) :=
  (measurableSet_lt measurable_const M.toSamplerData.likelihood_measurable).inter
    (measurableSet_timeTravelH M α i).compl

theorem measurableSet_timeTravelEscape_joint (α : ℝ) (i : ℕ) :
    MeasurableSet {p : ℝ × Point d | p.2 ∈ timeTravelEscape M α i p.1} := by
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  exact (measurableSet_lt measurable_fst (hL.comp measurable_snd)).inter
    ((measurableSet_timeTravelH M α i).compl.preimage measurable_snd)

theorem measurable_timeTravelEscape (α : ℝ) (i : ℕ) :
    Measurable (fun p : Point d × ℝ =>
      timeTravelAccept M p.1 (timeTravelEscape M α i p.2)) :=
  measurable_timeTravelAccept M (X := Prod.fst) (U := fun p => timeTravelEscape M α i p.2)
    measurable_fst ((measurableSet_timeTravelEscape_joint M α i).preimage
      (measurable_fst.snd.prodMk measurable_snd))

/-- One fewer improvement remains to be ruled out after reaching the
second target. When i is zero that target is empty. -/
theorem time_travel_weak (hx : x ∉ timeTravelH M α (i+1)) :
    timeTravelImprove M x ≤ 2*α ∨
    α < timeTravelAccept M x (timeTravelEscape M α i (M.likelihood x)) := by
  let A := {y | M.likelihood x < M.likelihood y}
  let B := {y | M.likelihood x < M.likelihood y ∧ y ∈ timeTravelH M α i}
  have hA : MeasurableSet A := measurableSet_lt measurable_const M.toSamplerData.likelihood_measurable
  have hB : MeasurableSet B := hA.inter (measurableSet_timeTravelH M α i)
  have h : timeTravelAccept M x B < α := lt_of_not_ge hx
  have hsub : A ⊆ B ∪ timeTravelEscape M α i (M.likelihood x) := by
    intro y hy
    by_cases he : y ∈ timeTravelH M α i
    · exact Or.inl ⟨hy,he⟩
    exact Or.inr ⟨hy,he⟩
  have hu := timeTravelAccept_cover M x hA hB
    (measurableSet_timeTravelEscape M α i (M.likelihood x)) hsub
  change timeTravelAccept M x A ≤ 2*α ∨ _
  exact or_iff_not_imp_left.mpr fun h' => by linarith only [h,h',hu]

private theorem travel_stay_attempt (x : Point d) (e : Point d) :
    massAcceptance M (M.mass x) x (x+e) =
      {y | M.likelihood x < M.likelihood y}.indicator (massAcceptance M 1 x) (x+e) := by
  by_cases he : M.likelihood x < M.likelihood (x+e)
  · have hm := (M.likelihood_lt_iff_mass_lt _ _).mp he
    simp [massAcceptance,indicator,hm,M.mass_lt_one,he]
  have hm := mt (M.likelihood_lt_iff_mass_lt _ _).mpr he
  simp [massAcceptance,indicator,hm,he]

/-- One whole birth at a site tied with the deletion threshold. The
bound uses only the paths on which every attempt is rejected. -/
theorem time_travel_kernel_stay (hα : 2*α ≤ 1) (hx : timeTravelImprove M x ≤ 2*α) :
    (1-2*α)^M.T ≤ replacementTest M (M.mass x)
      (({x} : Set (Point d)).indicator (fun _ => 1)) x := by
  let r := M.mass x
  let A := {y | M.likelihood x < M.likelihood y}
  let f := ({x} : Set (Point d)).indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator (measurableSet_singleton x)
  have bf (y) : |f y| ≤ 1 := by by_cases h : y = x <;> simp [f,h]
  have hn (k : ℕ) : 0 ≤ (attemptTest M r)^[k] f := by
    induction k with
    | zero => exact fun y => indicator_nonneg (fun _ _ => zero_le_one) y
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact attemptTest_nonneg M r ih
  have hm : MeasurableSet A := measurableSet_lt measurable_const M.toSamplerData.likelihood_measurable
  let a (e : Point d) := A.indicator (massAcceptance M 1 x) (x+e)
  have hi : Integrable a M.proposal := integrable_timeTravelAccept M x hm
  have hacc : (∫ e, a e ∂M.proposal) ≤ 2*α := hx
  have hpos : 0 ≤ 1-2*α := sub_nonneg.mpr hα
  suffices ∀ j : ℕ, (1-2*α)^j ≤ (attemptTest M r)^[j] f x from this M.T
  intro j
  induction j with
  | zero => simp [f]
  | succ j ih =>
    let g := (attemptTest M r)^[j] f
    have hg : 0 ≤ g := hn j
    have hj := integrable_attemptPayoff M r (measurable_iterate_attemptTest M r j hf)
      (abs_iterate_attemptTest_le M r j bf) x
    rw [pow_succ',Function.iterate_succ_apply',attemptTest_eq_integral]
    calc
      _ ≤ ∫ e, (1-a e)*(1-2*α)^j ∂M.proposal := by
        rw [integral_mul_const,integral_sub (integrable_const _) hi,integral_const,probReal_univ,
          one_smul]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_left hacc 1) (pow_nonneg hpos _)
      _ ≤ _ := by
        refine integral_mono (((integrable_const (1:ℝ)).sub hi).mul_const _) hj ?_
        intro e
        have he : a e = massAcceptance M r x (x+e) := (travel_stay_attempt M x e).symm
        have ha := massAcceptance_mem_Icc M r x (x+e)
        change (1-a e)*(1-2*α)^j ≤ massAcceptance M r x (x+e)*g (x+e) +
          (1-massAcceptance M r x (x+e))*g x
        rw [he]
        exact le_add_of_nonneg_of_le (mul_nonneg ha.1 (hg _))
          (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ha.2))

end ParticleReview.Shrinking
