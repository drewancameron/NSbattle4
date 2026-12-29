module

public import ParticleTimeBandStep
public import ParticleBandShared

/-! # The step mark of the time reduction as a finite sum of strict cuts

For `p > 0`, `m` cuts and a positive rank `a`, the mark
`y ↦ timeBandStep p c m (M.mass y / a)` is the weighted sum of the strict
rank indicators at the levels `u i * a`.  It is bounded by `|c|`, vanishes
at ranks at or above `a`, and indeed at ranks at or above `l * a` for one
`l < 1` independent of `a`.  At `a = r (t n)` its prior integral minus its
completed total at the strict stop, in band widths, is the same weighted
sum of the strict-total deficits.  All statements are exact identities on
each row.  No asymptotic estimate enters.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {p : ℝ}

/-! ### The deterministic step function -/

/-- The step function is Borel. -/
theorem measurable_timeBandStep (p c : ℝ) (m : ℕ) :
    Measurable (timeBandStep p c m) := by
  show Measurable (fun y : ℝ => ∑ i : Fin m, timeBandStepWeight c m i *
    (if y < timeBandStepLevel p m i then (1 : ℝ) else 0))
  refine Finset.measurable_sum _ fun i _ => ?_
  exact measurable_const.mul
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const)

/-- The step function is bounded by `|c|` everywhere. -/
theorem timeBandStep_abs_le (p c : ℝ) (m : ℕ) (y : ℝ) :
    |timeBandStep p c m y| ≤ |c| := by
  have hM : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : |timeBandStep p c m y| ≤ ∑ _i : Fin m, |c| / ((m : ℝ) + 1) := by
    unfold timeBandStep
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, timeBandStepWeight, abs_div, abs_of_pos hM]
    have h2 : |(if y < timeBandStepLevel p m i then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> simp
    calc |c| / ((m : ℝ) + 1) * |(if y < timeBandStepLevel p m i then (1 : ℝ) else 0)|
        ≤ |c| / ((m : ℝ) + 1) * 1 :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg (abs_nonneg c) hM.le)
      _ = |c| / ((m : ℝ) + 1) := mul_one _
  refine h1.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (m : ℝ) * (|c| / ((m : ℝ) + 1)) = |c| * ((m : ℝ) / ((m : ℝ) + 1)) := by ring
    _ ≤ |c| * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hM).2 (by linarith)) (abs_nonneg c)
    _ = |c| := mul_one _

/-- The step function vanishes at every point at or above all levels. -/
theorem timeBandStep_eq_zero_of_le (p c : ℝ) (m : ℕ) {y : ℝ}
    (h : ∀ i : Fin m, timeBandStepLevel p m i ≤ y) :
    timeBandStep p c m y = 0 := by
  unfold timeBandStep
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [not_lt.mpr (h i)]

/-! ### The mark on the state space -/

/-- The step function of the rank divided by the level `a`. -/
def timeBandMark (M : Model d) (p c : ℝ) (m : ℕ) (a : ℝ) (y : Point d) : ℝ :=
  timeBandStep p c m (M.mass y / a)

/-- The mark is Borel at every level. -/
theorem timeBandMark_measurable (M : Model d) (p c : ℝ) (m : ℕ) (a : ℝ) :
    Measurable (timeBandMark M p c m a) :=
  (measurable_timeBandStep p c m).comp (M.measurable_mass.div_const a)

/-- The mark is bounded by `|c|` at every level. -/
theorem timeBandMark_abs_le (M : Model d) (p c : ℝ) (m : ℕ) (a : ℝ) (y : Point d) :
    |timeBandMark M p c m a y| ≤ |c| :=
  timeBandStep_abs_le p c m _

/-- The mark is integrable under the prior at every level. -/
theorem timeBandMark_integrable (M : Model d) (p c : ℝ) (m : ℕ) (a : ℝ) :
    Integrable (timeBandMark M p c m a) M.prior :=
  Integrable.of_bound (timeBandMark_measurable M p c m a).aestronglyMeasurable |c|
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact timeBandMark_abs_le M p c m a y)

/-- At a positive level the mark is the weighted sum of the strict rank
indicators at the levels `u i * a`. -/
theorem timeBandMark_eq_sum (M : Model d) (p c : ℝ) (m : ℕ) {a : ℝ} (ha : 0 < a)
    (y : Point d) :
    timeBandMark M p c m a y =
      ∑ i : Fin m, timeBandStepWeight c m i *
        rankMark M (timeBandStepLevel p m i * a) y := by
  simp only [timeBandMark, timeBandStep, rankMark, cutTest, div_lt_iff₀ ha]

/-- The same representation as an equality of functions. -/
theorem timeBandMark_eq_sum_fun (M : Model d) (p c : ℝ) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    timeBandMark M p c m a = fun y : Point d =>
      ∑ i : Fin m, timeBandStepWeight c m i *
        rankMark M (timeBandStepLevel p m i * a) y :=
  funext (timeBandMark_eq_sum M p c m ha)

/-- The mark vanishes at every rank at or above the positive level `a`. -/
theorem timeBandMark_eq_zero (M : Model d) (hp : 0 < p) (c : ℝ) (m : ℕ) {a : ℝ}
    (ha : 0 < a) {y : Point d} (h : a ≤ M.mass y) :
    timeBandMark M p c m a y = 0 :=
  timeBandStep_eq_zero_of_le p c m fun i =>
    (timeBandStepLevel_mem_Ioo hp m i).2.le.trans ((one_le_div ha).2 h)

/-- **Strict interior support.** One `l < 1`, independent of the level and
of the weight, bounds the relative rank of every point at which the mark is
nonzero. -/
theorem timeBandMark_support (M : Model d) (hp : 0 < p) (c : ℝ) (m : ℕ) :
    ∃ l ∈ Ioo (0 : ℝ) 1, ∀ a : ℝ, 0 < a → ∀ y : Point d,
      l * a ≤ M.mass y → timeBandMark M p c m a y = 0 := by
  have hM : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hq : 0 < 1 / p := one_div_pos.2 hp
  have hb0 : (0 : ℝ) < ((m : ℝ) + 1 / 2) / ((m : ℝ) + 1) := by positivity
  have hb1 : ((m : ℝ) + 1 / 2) / ((m : ℝ) + 1) < 1 := (div_lt_one hM).2 (by linarith)
  refine ⟨(((m : ℝ) + 1 / 2) / ((m : ℝ) + 1)) ^ (1 / p),
    ⟨Real.rpow_pos_of_pos hb0 _, Real.rpow_lt_one hb0.le hb1 hq⟩, fun a ha y h => ?_⟩
  refine timeBandStep_eq_zero_of_le p c m fun i => ?_
  refine le_trans ?_ ((le_div_iff₀ ha).2 h)
  unfold timeBandStepLevel
  have hi : ((i.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast i.isLt
  refine Real.rpow_le_rpow (by positivity) ?_ hq.le
  exact (div_le_div_iff_of_pos_right hM).2 (by linarith)

/-- The prior integral of the mark at a level in `(0,1]`. -/
theorem timeBandMark_integral (M : Model d) (hp : 0 < p) (c : ℝ) (m : ℕ) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∫ y, timeBandMark M p c m a y ∂M.prior =
      ∑ i : Fin m, timeBandStepWeight c m i * (timeBandStepLevel p m i * a) := by
  have hri (b : ℝ) : Integrable (rankMark M b) M.prior :=
    Integrable.of_bound (rankMark_measurable M b).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact rankMark_bound M b x)
  simp only [timeBandMark_eq_sum M p c m ha0]
  rw [integral_finsetSum _ fun i _ => (hri _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := timeBandStepLevel_mem_Ioo hp m i
  rw [integral_const_mul, integral_rankMark M
    ⟨mul_nonneg hi.1.le ha0.le, by nlinarith [mul_nonneg (sub_nonneg.2 hi.2.le) ha0.le]⟩]

/-! ### Completed totals -/

private lemma gridTotal_mul_add {M : Model d} (S : RefreshSchedule M) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) (g h : Point d → ℝ) (a : ℝ) :
    gridTotal S (fun x => a * g x + h x) n ω k =
      a * gridTotal S g n ω k + gridTotal S h n ω k := by
  have hd (w : ℝ) (x : Point d) : w * (a * g x + h x) = a * (w * g x) + w * h x := by
    ring
  simp only [gridTotal, RefreshSchedule.liveMean, hd, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- The completed total is linear over a finite weighted sum of marks. -/
theorem gridTotal_weighted_sum {M : Model d} (S : RefreshSchedule M) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (g : ι → Point d → ℝ) :
    gridTotal S (fun x => ∑ i ∈ s, w i * g i x) n ω k =
      ∑ i ∈ s, w i * gridTotal S (g i) n ω k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gridTotal, RefreshSchedule.liveMean]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [gridTotal_mul_add, ih]

/-- The completed total of the mark at a positive level is the weighted sum
of the completed strict-cut totals, on every stream and at every index. -/
theorem timeBandMark_gridTotal (M : Model d) (p c : ℝ) (m : ℕ) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    gridTotal (.gaussian M) (timeBandMark M p c m a) n ω k =
      ∑ i : Fin m, timeBandStepWeight c m i *
        gridTotal (.gaussian M) (rankMark M (timeBandStepLevel p m i * a)) n ω k := by
  rw [timeBandMark_eq_sum_fun M p c m ha, gridTotal_weighted_sum]

/-- **The finite mark identity at the strict stop.** In band widths, the
prior integral of the mark at the crossing rank minus its completed total at
the first strict uncapped hit is the weighted sum of the strict-total
deficits at the levels `u i * r (t n)`.  This holds on every stream. -/
theorem timeBandMark_deficit (M : Model d) (c : ℝ) (m : ℕ) (δ t : ℕ → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (ht : 0 < t n) (hp : 0 < p) :
    ((∫ y, timeBandMark M p c m (r (t n)) y ∂M.prior) -
        gridTotal (.gaussian M) (timeBandMark M p c m (r (t n))) n ω
          (stopIndex M.toSamplerData n ω (δ n))) / bandWidth n (t n) =
      ∑ i : Fin m, timeBandStepWeight c m i *
        bandDeficit M δ t n ω (timeBandStepLevel p m i * r (t n)) := by
  have hr0 : 0 < r (t n) := Real.exp_pos _
  have hr1 : r (t n) ≤ 1 := by
    have h := Real.exp_le_exp.mpr (show -t n ≤ 0 by linarith)
    rw [Real.exp_zero] at h
    exact h
  rw [timeBandMark_integral M hp c m hr0 hr1, timeBandMark_gridTotal M p c m hr0,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bandDeficit
  ring

end ParticleReview.Shrinking
