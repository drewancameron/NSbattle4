module

public import ParticleReports

/-! # How often a fixed historical rank can meet a moving strip

The grid is fixed before summing over eligible parents or destinations.
The bound holds at every rank, including both boundaries of the strip.
The same estimate can therefore be integrated against arbitrary finite
measures, including proposal laws with atoms. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {H η : ℝ}

def stripVisits (n : ℕ) (H η z : ℝ) : Finset ℕ :=
  (Finset.range (completed n H)).filter (fun j => |z - r (j / population n)| ≤ η)

def stripBound (n : ℕ) (H η : ℝ) : ℝ := 2 * η * population n / r H + 1

theorem stripVisits_card_le (n : ℕ) (hH : 0 ≤ H) (hη : 0 ≤ η) (z : ℝ) :
    ((stripVisits n H η z).card : ℝ) ≤ stripBound n H η := by
  let J := stripVisits n H η z
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hr : 0 < r H := Real.exp_pos _
  by_cases hj : J.Nonempty
  · let l := J.min' hj
    let u := J.max' hj
    have hl := Finset.mem_filter.mp (show l ∈ stripVisits n H η z from J.min'_mem hj)
    have hu := Finset.mem_filter.mp (show u ∈ stripVisits n H η z from J.max'_mem hj)
    have hlu : l ≤ u := J.min'_le u (J.max'_mem hj)
    have hJ : J ⊆ Finset.Icc l u := fun j h =>
      Finset.mem_Icc.mpr ⟨J.min'_le j h,J.le_max' j h⟩
    have hc := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hJ)
    rw [Nat.card_Icc, Nat.cast_sub (by omega : l ≤ u+1), Nat.cast_add_one] at hc
    have htime : (u:ℝ)/N ≤ H := by
      rw [div_le_iff₀ hN, mul_comm]
      exact (Nat.cast_le.mpr (Finset.mem_range.mp hu.1).le).trans (Nat.floor_le (mul_nonneg hN.le hH))
    have hdist : r (l/N) - r (u/N) ≤ 2 * η := by
      linarith [(abs_le.mp hl.2).1,(abs_le.mp hu.2).2]
    have hrw : r (l/N) = Real.exp ((u:ℝ)/N-l/N) * r (u/N) := by
      unfold r
      rw [← Real.exp_add]
      ring_nf
    have hd : ((u:ℝ)/N-l/N) * r H ≤ 2 * η := by
      apply le_trans _ hdist
      rw [hrw, ← sub_one_mul]
      have h0 := sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlu) hN.le)
      exact mul_le_mul (by linarith [Real.add_one_le_exp ((u:ℝ)/N-l/N)])
        (Real.exp_le_exp.mpr (neg_le_neg htime)) hr.le
        (sub_nonneg.mpr (Real.one_le_exp h0))
    rw [← sub_div,div_mul_eq_mul_div,div_le_iff₀ hN,← le_div_iff₀ hr] at hd
    change (J.card:ℝ) ≤ 2 * η * N / r H + 1
    linarith
  · change (J.card:ℝ) ≤ 2 * η * N / r H + 1
    rw [Finset.not_nonempty_iff_eq_empty.mp hj,Finset.card_empty,Nat.cast_zero]
    positivity

/-- Grid sum inside a finite-measure integral. No diffuseness is assumed. -/
theorem strip_measure_sum_le (M : Model d) (n : ℕ) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (μ : Measure (Point d)) [IsFiniteMeasure μ] :
    (∑ j ∈ Finset.range (completed n H), μ.real
      (M.mass ⁻¹' Ico (r (j/population n)-η) (r (j/population n)+η))) ≤
      μ.real univ * stripBound n H η := by
  let J := Finset.range (completed n H)
  let A j := M.mass ⁻¹' Ico (r ((j:ℕ)/population n)-η) (r (j/population n)+η)
  have hm j : MeasurableSet (A j) := M.measurable_mass measurableSet_Ico
  let F (j : ℕ) := (A j).indicator (1 : Point d → ℝ)
  have hi j : Integrable (F j) μ := (integrable_const _).indicator (hm j)
  have he j : μ.real (A j) = ∫ x, F j x ∂μ := (integral_indicator_one (hm j)).symm
  change (∑ j ∈ J, μ.real (A j)) ≤ _
  simp_rw [he]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  refine (integral_mono (integrable_finsetSum _ fun j _ => hi j)
    (integrable_const (stripBound n H η)) ?_).trans_eq (by simp)
  intro x
  apply le_trans _ (stripVisits_card_le n hH hη (M.mass x))
  simp only [stripVisits, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_le_sum
  intro j _
  by_cases hx : x ∈ A j
  · change M.mass x ∈ Ico _ _ at hx
    have he' : |M.mass x - r (j/population n)| ≤ η := by
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2]
    change x ∈ A j at hx
    rw [ite_eq_left he',show F j x = 1 from indicator_of_mem hx _]
  · rw [show F j x = 0 from indicator_of_notMem hx _]
    split <;> norm_num


private theorem step_test_change (M : Model d) (R : Kernel (Point d) (Point d))
    [IsMarkovKernel R] (a : ℝ) {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C : ℝ} (bf : ∀ y, |f y| ≤ C) (bg : ∀ y, |g y| ≤ C) (x : Point d) :
    |refreshStep M R a f x - refreshStep M R a g x| ≤
      |f x - g x| + ∫ y, |f y - g y| ∂R x := by
  have hi (u : Point d → ℝ) (hu : Measurable u) (bu : ∀ y, |u y| ≤ C) :
      Integrable (fun y => if M.mass y < a then u y else u x) (R x) := by
    refine .of_bound (Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
      hu measurable_const).aestronglyMeasurable C (ae_of_all _ fun y => ?_)
    split <;> exact bu _
  have hd : Integrable (fun y => |f y - g y|) (R x) :=
    ((Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ bf)).sub
      (.of_bound hg.aestronglyMeasurable C (ae_of_all _ bg))).abs
  rw [refreshStep,refreshStep, ← integral_sub (hi f hf bf) (hi g hg bg)]
  have hb := (integrable_const |f x - g x|).add hd
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le hb ?_)
  · simp only [Pi.add_apply,integral_add (integrable_const _) hd,integral_const,probReal_univ,one_smul,le_refl]
  filter_upwards with y
  simp only [Real.norm_eq_abs, Pi.add_apply]
  split
  · exact le_add_of_nonneg_left (abs_nonneg _)
  · exact le_add_of_nonneg_right (abs_nonneg _)

/-- Control of the difference of two transition operators. Sum at one fixed seed before taking a spatial
supremum. Both the test and the two possible cuts can vary with the cell.
No reversibility or atomlessness of a proposal is required. -/
theorem summed_refresh_change (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (n : ℕ) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (a b : ℕ → ℝ)
    (ha : ∀ j < completed n H, |a j - r (j/population n)| ≤ η)
    (hb : ∀ j < completed n H, |b j - r (j/population n)| ≤ η)
    {F : ℕ → Point d → ℝ} (hf : ∀ j, Measurable (F j))
    {C : ℝ} (bf : ∀ j y, |F j y| ≤ C) (x : Point d) :
    (∑ j ∈ Finset.range (completed n H),
      |refreshProduct M Rs (a j) (F j) x - refreshProduct M Rs (b j) (F j) x|) ≤
      (2 ^ Rs.length - 1) * (2*C) * stripBound n H η := by
  induction Rs generalizing x with
  | nil => simp [refreshProduct]
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    let J := Finset.range (completed n H)
    let A j := M.mass ⁻¹' Ico (r ((j:ℕ)/population n)-η) (r (j/population n)+η)
    let G (u : ℕ → ℝ) j := refreshProduct M Rs (u j) (F j)
    let D j y := |G a j y - G b j y|
    have hm (u : ℕ → ℝ) j : Measurable (G u j) :=
      measurable_refreshProduct M Rs hRs _ (hf j)
    have hG (u : ℕ → ℝ) j y : |G u j y| ≤ C :=
      abs_refreshProduct_le M Rs hRs _ (bf j) y
    have hi j : Integrable (D j) (R x) :=
      ((Integrable.of_bound (hm a j).aestronglyMeasurable C (ae_of_all _ (hG a j))).sub
        (.of_bound (hm b j).aestronglyMeasurable C (ae_of_all _ (hG b j)))).abs
    let K := (2 ^ Rs.length - 1) * (2*C) * stripBound n H η
    have hd : (∑ j ∈ J, ∫ y, D j y ∂R x) ≤ K := by
      rw [← integral_finsetSum _ (fun j _ => hi j)]
      exact (integral_mono (integrable_finsetSum _ fun j _ => hi j)
        (integrable_const K) (ih hRs)).trans_eq (by simp)
    have hA : (∑ j ∈ J, (R x).real (A j)) ≤ stripBound n H η := by
      simpa only [probReal_univ,one_mul] using strip_measure_sum_le M n hH hη (R x)
    have hC := (abs_nonneg _).trans (bf 0 x)
    calc
      _ ≤ ∑ j ∈ J, ((D j x + (∫ y, D j y ∂R x)) + 2*C*(R x).real (A j)) := by
        apply Finset.sum_le_sum
        intro j hj
        have h₁ := abs_le.mp (ha j (Finset.mem_range.mp hj))
        have h₂ := abs_le.mp (hb j (Finset.mem_range.mp hj))
        have hcut := abs_refreshStep_sub_le_strip M R
          (l := r (j/population n)-η) (u := r (j/population n)+η)
          (a := a j) (b := b j) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
          (hm b j) (hG b j) x
        exact (abs_sub_le _ (refreshStep M R (a j) (G b j) x) _).trans
          (add_le_add (step_test_change M R (a j) (hm a j) (hm b j) (hG a j) (hG b j) x) hcut)
      _ ≤ K + K + 2*C * stripBound n H η := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
        exact add_le_add (add_le_add (ih hRs x) hd) (mul_le_mul_of_nonneg_left hA (by positivity))
      _ = _ := by rw [List.length_cons,pow_succ]; unfold K; ring

end ParticleReview
