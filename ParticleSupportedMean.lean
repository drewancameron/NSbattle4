module

public import ParticleSupported
import all EvidencePositiveEquation
import EvidencePoissonTimes

/-! # The constrained-prior mean of a supported scheduled response

Reversibility is used separately at each cut in each ordered word. All
suffixes are already supported inside the next cut. Hence integrating the
word under the prior gives exactly the prior integral of the terminal test.
Summing simplex volumes supplies the exponential needed for normalization. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview

variable {d k : ℕ} {M : Model d} (S : RefreshSchedule M)
  {f : Point d → ℝ} {s t C : ℝ}

private theorem cut_supported (hz : ∀ x, r s ≤ M.mass x → f x = 0) :
    cutTest M (r s) f = f := by
  funext x
  unfold cutTest
  split
  · rfl
  · exact (hz x (le_of_not_gt ‹_›)).symm

theorem integral_supportedStep (hrev : S.Reversible)
    (hz : ∀ x, r s ≤ M.mass x → f x = 0) (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    (∫ x, supportedStep S s f x ∂M.prior) = ∫ x, f x ∂M.prior := by
  have h := fluidLiveMean_refreshProduct M S.moves S.markov_moves (S.reversible_moves hrev) s hf hb
  unfold fluidLiveMean at h
  rw [cut_supported hz] at h
  exact (div_left_inj' (show r s ≠ 0 from (Real.exp_pos _).ne')).mp h

theorem integral_supportedWord (hrev : S.Reversible)
    (hs : 0 ≤ s) (hst : s ≤ t) (hz : ∀ x, r t ≤ M.mass x → f x = 0)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) {u : Fin k → ℝ} (hu : u ∈ timeSimplex k s t) :
    (∫ x, supportedWord S u f x ∂M.prior) = ∫ x, f x ∂M.prior := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have h₀ := hu.2 0
    have ht : Fin.tail u ∈ timeSimplex k (u 0) t := by
      refine ⟨hu.1.comp Fin.strictMono_succ, fun i => ?_⟩
      exact ⟨hu.1 (Fin.succ_pos i), (hu.2 i.succ).2⟩
    have h0 := hs.trans h₀.1.le
    have hz' := (scheduled_word_supported S h0 h₀.2.le hz ht).2
    have hm : Measurable (supportedWord S (Fin.tail u) f) :=
      (measurable_supportedWord S k hf).comp (measurable_const.prodMk measurable_id)
    rw [← Fin.cons_self_tail u, supportedWord_cons, integral_supportedStep S hrev hz'
      hm (abs_supportedWord_le S (Fin.tail u) hb)]
    exact ih h0 h₀.2.le ht

theorem integral_supportedTerm (hrev : S.Reversible)
    (hs : 0 ≤ s) (hst : s ≤ t) (hz : ∀ x, r t ≤ M.mass x → f x = 0)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) (k : ℕ) :
    (∫ x, supportedTerm S s t f k x ∂M.prior) =
      ((t-s)^k / k.factorial) * ∫ x, f x ∂M.prior := by
  have : IsFiniteMeasure (volume.restrict (timeSimplex k s t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact timeSimplex_volume_lt_top ..⟩
  have hi : Integrable (fun p : (Fin k → ℝ) × Point d => supportedWord S p.1 f p.2)
      ((volume.restrict (timeSimplex k s t)).prod M.prior) :=
    .of_bound (measurable_supportedWord S k hf).aestronglyMeasurable C
      (ae_of_all _ fun p => abs_supportedWord_le S p.1 hb p.2)
  unfold supportedTerm
  rw [← integral_integral_swap hi]
  calc
    _ = ∫ _ in timeSimplex k s t, (∫ x, f x ∂M.prior) :=
      setIntegral_congr_fun (measurableSet_timeSimplex _ _ _)
        (fun _ hu => integral_supportedWord S hrev hs hst hz hf hb hu)
    _ = _ := by rw [setIntegral_const, timeSimplex_real_volume k hst, smul_eq_mul]

theorem integral_backward_supported (hrev : S.Reversible)
    (hs : 0 ≤ s) (hst : s ≤ t) (hz : ∀ x, r t ≤ M.mass x → f x = 0)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    (∫ x, refreshBackward M S.moves s t f x ∂M.prior) =
      Real.exp (t-s) * ∫ x, f x ∂M.prior := by
  have hi (k : ℕ) : Integrable (supportedTerm S s t f k) M.prior :=
    .of_bound (measurable_supportedTerm S s t hf k).aestronglyMeasurable _
      (ae_of_all _ (abs_supportedTerm_le S hst hb k))
  rw [backward_supported S hs hst hz]
  unfold supportedEvolution
  rw [sum_under_integral hi ((Real.summable_pow_div_factorial (t-s)).mul_left C)
    (fun k => ae_of_all _ (abs_supportedTerm_le S hst hb k))]
  simp_rw [integral_supportedTerm S hrev hs hst hz hf hb]
  rw [tsum_mul_right,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

theorem fluidLiveMean_backward_supported (hrev : S.Reversible)
    (hs : 0 ≤ s) (hst : s ≤ t) (hz : ∀ x, r t ≤ M.mass x → f x = 0)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    fluidLiveMean M s (refreshBackward M S.moves s t f) = fluidLiveMean M t f := by
  rw [fluidLiveMean, fluidLiveMean, cut_supported (backward_eq_zero_of_mass_ge S hs hst hz),
    cut_supported hz, integral_backward_supported S hrev hs hst hz hf hb]
  rw [div_eq_div_iff (show r s ≠ 0 from (Real.exp_pos _).ne')
    (show r t ≠ 0 from (Real.exp_pos _).ne'), mul_comm (Real.exp _), mul_assoc, r, r,
    ← Real.exp_add, show t-s + -t = -s by ring]

/-- The moving strict cut preserves its terminal constrained mean at all
earlier times, including the initial prior at zero. -/
theorem fluidLiveMean_backward_cut (hrev : S.Reversible)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    fluidLiveMean M s (refreshBackward M S.moves s t (cutTest M (r t) f)) =
      fluidLiveMean M t f := by
  have hz (x) (hx : r t ≤ M.mass x) : cutTest M (r t) f x = 0 :=
    ite_eq_right (not_lt.mpr hx)
  have hm : Measurable (cutTest M (r t) f) := Measurable.ite
    (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  have bb (x) : |cutTest M (r t) f x| ≤ C := by
    unfold cutTest
    split
    · exact hb x
    · simpa using (abs_nonneg _).trans (hb x)
  rw [fluidLiveMean_backward_supported S hrev hs hst hz hm bb,
    fluidLiveMean,cut_supported hz]
  rfl

end ParticleReview
