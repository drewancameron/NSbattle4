module

public import ParticleReports

/-! # The forcing and response integral for completed marked totals

The deterministic estimates use only that the scheduled factors are Markov
kernels. The terminal mark may be bounded Borel. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {g : Point d → ℝ} {C : ℝ}

/-- The shell terms cancel in the difference between the birth and live drifts. -/
def totalForcing (g : Point d → ℝ) (s : ℝ) : Point d → ℝ :=
  cutTest M (r s) (fun x => refreshProduct M S.moves (r s) g x - g x)

theorem measurable_totalForcing (hg : Measurable g) :
    Measurable (Function.uncurry (totalForcing S g)) := by
  have hr : Measurable r := Real.measurable_exp.comp measurable_id.neg
  have hprod := measurable_refreshProduct_param M S.moves S.markov_moves hr
    (f := fun _ => g) (hg.comp measurable_snd)
  exact Measurable.ite (measurableSet_lt (M.measurable_mass.comp measurable_snd)
    (hr.comp measurable_fst)) (hprod.sub (hg.comp measurable_snd)) measurable_const

theorem abs_totalForcing_le (hb : ∀ x, |g x| ≤ C) (s : ℝ) (x : Point d) :
    |totalForcing S g s x| ≤ 2*C := by
  unfold totalForcing cutTest
  split
  · have h := abs_refreshProduct_le M S.moves S.markov_moves (r s) hb x
    exact (abs_sub _ _).trans (by linarith [hb x])
  · have hC := (abs_nonneg _).trans (hb x)
    rw [abs_zero]
    positivity

/-- Weighted integrand, with the lower time kept separate from the integration variable. -/
def totalIntegrand (g : Point d → ℝ) (s v : ℝ) (x : Point d) : ℝ :=
  r v * refreshBackward M S.moves s v (totalForcing S g v) x

private theorem measurable_weightedResponse (f : ℝ → Point d → ℝ)
    (hf : Measurable (Function.uncurry f)) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun p : ℝ × Point d => r p.1 * refreshBackward M S.moves s p.1 (f p.1) p.2) := by
  have hr : Measurable r := Real.measurable_exp.comp measurable_id.neg
  have hF : Measurable (Function.uncurry (fun p : ℝ × Point d => f p.1)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h := measurable_refreshBackward_param M S.moves S.markov_moves
    (s := fun _ : ℝ × Point d => s) measurable_const measurable_fst (fun _ => hs) measurable_snd hF
  exact (hr.comp measurable_fst).mul h

theorem measurable_totalIntegrand (hg : Measurable g) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (Function.uncurry (totalIntegrand S g s)) :=
  measurable_weightedResponse S _ (measurable_totalForcing S hg) hs

theorem abs_totalIntegrand_le (hb : ∀ x, |g x| ≤ C)
    {s t v : ℝ} (hs : 0 ≤ s) (hv : v ∈ Icc s t) (x : Point d) :
    |totalIntegrand S g s v x| ≤ 2*C*Real.exp (2*t) := by
  have hC := (abs_nonneg _).trans (hb x)
  have hr : |r v| ≤ 1 := by
    rw [abs_of_pos (show 0 < r v from Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hs.trans hv.1))
  unfold totalIntegrand
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hr).trans
  have hsum := (Real.summable_pow_div_factorial (2*(v-s))).mul_left (2*C)
  apply (tsum_of_norm_bounded
    (f := fun k => refreshBackwardTerm M S.moves v (totalForcing S g v) k s x)
    hsum.hasSum (fun k => abs_refreshBackwardTerm_le M S.moves S.markov_moves hs hv.1
      (abs_totalForcing_le S hb v) k x)).trans
  rw [tsum_mul_left, show (∑' k : ℕ, (2*(v-s))^k / k.factorial) = Real.exp (2*(v-s)) by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hv.2])) (by positivity)

theorem integrableOn_totalIntegrand (hg : Measurable g) (hb : ∀ x, |g x| ≤ C)
    {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (x : Point d) :
    IntegrableOn (fun v => totalIntegrand S g s v x) (Ioo s t) := by
  refine IntegrableOn.of_bound (by simp [Real.volume_Ioo])
    (((measurable_totalIntegrand S hg hs).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (2*C*Real.exp (2*t)) ?_
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun v hv =>
    abs_totalIntegrand_le S hb hs (Ioo_subset_Icc_self hv) x)

end ParticleReview
