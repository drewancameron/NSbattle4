module

public import SourceBernstein

/-! # Exponential prefix estimates on a decreasing family of events

The one-step estimate is tested on measurable past events. Truncating
the increments from above gives bounded products on every finite horizon.
Increasing the horizon and truncation together covers all crossings.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m)

private theorem prefix_cond_le {Y : Ω → ℝ} (i : ℕ) (hi : Integrable Y P)
    (ht : ∀ A : Set Ω, MeasurableSet[F i] A → (∫ ω in A, Y ω ∂P) ≤ P.real A) :
    P[Y | F i] ≤ᵐ[P] fun _ => (1 : ℝ) := by
  apply ae_le_of_ae_le_trim (hm := F.le i)
  refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim _ stronglyMeasurable_condExp)
    (integrable_const 1) fun A hA _ => ?_
  rw [← setIntegral_trim _ stronglyMeasurable_condExp hA,
    ← setIntegral_trim _ stronglyMeasurable_const hA, setIntegral_condExp (F.le i) hi hA,
    setIntegral_const,smul_eq_mul,mul_one]
  exact ht A hA

private theorem prefix_exp_bounded (S : ℕ → Set Ω) (hS : Antitone S)
    (hm : ∀ i, MeasurableSet[F i] (S i))
    (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable[F (i+1)] (X i))
    (b : ℝ) (hb : ∀ i ω, X i ω ≤ b)
    (he : ∀ (i : ℕ) (A : Set Ω), MeasurableSet[F i] A → A ⊆ S i →
      (∫ ω in A ∩ S (i+1), exp (X i ω) ∂P) ≤ P.real A)
    (h : ℝ) (J : ℕ) :
    P.real {ω | ∃ j ≤ J, ω ∈ S j ∧ h ≤ ∑ i ∈ Finset.range j, X i ω} ≤ exp (-h) := by
  let Y := fun i => (S (i+1)).indicator (fun ω => exp (X i ω))
  let Z := fun j => (S j).indicator (fun ω => exp (∑ i ∈ Finset.range j, X i ω))
  have hzm (j) : Measurable[F j] (Z j) := by
    refine Measurable.indicator (Measurable.exp (Finset.measurable_fun_sum _ ?_)) (hm j)
    exact fun i hi => (hx i).mono (F.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) le_rfl
  have hym (i) : Measurable (Y i) :=
    ((hx i).exp.indicator (hm (i+1))).mono (F.le _) le_rfl
  have hyb (i ω) : ‖Y i ω‖ ≤ exp b := by
    by_cases hw : ω ∈ S (i+1)
    · simp only [Y,indicator_of_mem hw,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (hb i ω)
    simp only [Y,indicator_of_notMem hw,norm_zero]
    exact (exp_pos _).le
  have hyi (i) : Integrable (Y i) P :=
    Integrable.of_bound (hym i).aestronglyMeasurable _ (ae_of_all _ (hyb i))
  have hys (i) : P[Y i | F i] ≤ᵐ[P] fun _ => (1 : ℝ) := by
    apply prefix_cond_le P F i (hyi i)
    intro A hA
    have hsub : A ∩ S i ∩ S (i+1) = A ∩ S (i+1) := by
      rw [inter_assoc,inter_eq_self_of_subset_right (hS (Nat.le_succ i))]
    have hu := he i (A ∩ S i) (hA.inter (hm i)) inter_subset_right
    rw [hsub] at hu
    unfold Y
    rw [setIntegral_indicator (F.le _ _ (hm (i+1)))]
    exact hu.trans (measureReal_mono inter_subset_left)
  have hsucc (j) : Z (j+1) = Z j * Y j := by
    ext ω
    by_cases hw : ω ∈ S (j+1)
    · have hw' : ω ∈ S j := hS (Nat.le_succ j) hw
      simp only [Z,Y,Pi.mul_apply,indicator_of_mem hw,indicator_of_mem hw',
        Finset.sum_range_succ,exp_add]
    simp only [Z,Y,Pi.mul_apply,indicator_of_notMem hw,mul_zero]
  have hz0 : Z 0 = (S 0).indicator (fun _ => (1:ℝ)) := by simp [Z]
  have hzi (j) : Integrable (Z j) P := by
    induction j with
    | zero =>
      rw [hz0]
      exact (integrable_const _).indicator (F.le _ _ (hm _))
    | succ j ih =>
      rw [hsucc]
      exact ih.mul_bdd (hym j).aestronglyMeasurable (ae_of_all _ (hyb j))
  have hpos (j ω) : 0 ≤ Z j ω := indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have hsm : Supermartingale Z F P := by
    apply supermartingale_nat (fun j => (hzm j).stronglyMeasurable) hzi
    intro j
    rw [hsucc]
    have hpull := condExp_mul_of_stronglyMeasurable_left (hzm j).stronglyMeasurable
      ((hsucc j) ▸ (hzi (j+1))) (hyi j)
    filter_upwards [hpull,hys j] with ω heq hy
    rw [heq,Pi.mul_apply]
    exact (mul_le_mul_of_nonneg_left hy (hpos j ω)).trans_eq (mul_one _)
  rw [exp_neg,← one_div,le_div_iff₀' (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos h).le).trans
    ((nonnegative_supermartingale_crossing hsm hpos J (exp_pos h).le).trans ?_)
  · rintro ω ⟨j,hj,hw,hh⟩
    refine ⟨j,hj,?_⟩
    unfold Z
    rw [indicator_of_mem hw]
    exact exp_le_exp.mpr hh
  rw [hz0,integral_indicator_const _ (F.le _ _ (hm 0)),smul_eq_mul,mul_one]
  exact (measureReal_mono (subset_univ _)).trans_eq (by simp)

/-- Simultaneous control of all partial sums on surviving prefixes. Only
the exponentials of individual increments need to be integrable. -/
theorem time_travel_prefix_exp (S : ℕ → Set Ω) (hS : Antitone S)
    (hm : ∀ i, MeasurableSet[F i] (S i))
    (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable[F (i+1)] (X i))
    (hi : ∀ i, Integrable (fun ω => exp (X i ω)) P)
    (he : ∀ (i : ℕ) (A : Set Ω), MeasurableSet[F i] A → A ⊆ S i →
      (∫ ω in A ∩ S (i+1), exp (X i ω) ∂P) ≤ P.real A)
    (h : ℝ) :
    ∃ A : Set Ω, MeasurableSet A ∧ P.real A ≤ exp (-h) ∧
      ∀ ω ∉ A, ∀ j : ℕ, ω ∈ S j → (∑ i ∈ Finset.range j, X i ω) ≤ h := by
  let T := fun (b i : ℕ) ω => min (X i ω) (b:ℝ)
  let A := fun b : ℕ => {ω | ∃ j ≤ b, ω ∈ S j ∧ h ≤ ∑ i ∈ Finset.range j, T b i ω}
  have ha : Monotone A := by
    rintro b c hbc ω ⟨j,hj,hw,hh⟩
    exact ⟨j,hj.trans hbc,hw,hh.trans (Finset.sum_le_sum fun i _ =>
      min_le_min le_rfl (Nat.cast_le.mpr hbc))⟩
  have hb (b : ℕ) : P.real (A b) ≤ exp (-h) := by
    apply prefix_exp_bounded P F S hS hm (T b) (fun i => (hx i).min measurable_const)
      b (fun _ _ => min_le_right ..) _ h b
    intro i U hu hs
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
      (hi i).restrict (ae_of_all _ fun _ => exp_le_exp.mpr (min_le_left ..))).trans
      (he i U hu hs)
  have hlim : Tendsto (fun b => P.real (A b)) atTop (𝓝 (P.real (⋃ b, A b))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop ha)
  refine ⟨toMeasurable P (⋃ b, A b),measurableSet_toMeasurable ..,?_,?_⟩
  · rw [measureReal_def,measure_toMeasurable]
    exact le_of_tendsto' hlim hb
  intro ω hw j hj
  by_contra! hh
  obtain ⟨i,_,hi⟩ := (Finset.range (j+1)).exists_max_image
    (fun i => X i ω) Finset.nonempty_range_add_one
  obtain ⟨b,hb⟩ := exists_nat_gt (X i ω)
  apply hw
  apply subset_toMeasurable P _
  refine mem_iUnion.mpr ⟨max j b,j,le_max_left ..,hj,hh.le.trans_eq ?_⟩
  refine Finset.sum_congr rfl fun k hk => (min_eq_left ?_).symm
  exact (hi k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))).trans
    (hb.le.trans (Nat.cast_le.mpr (le_max_right ..)))

end ParticleReview.Shrinking
