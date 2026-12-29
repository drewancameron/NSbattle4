module

public import ParticleModerateModeEntryMiss
import all ParticleLateRareHit
import RefreshGaussianRows

/-! # Occupancy of moving Borel sets at the uncapped stop

Once the live cloud enters a compact peak region, a set strictly
inside every subsequent cutoff has an entrance chance proportional
to its prior volume per birth. A successful entrance persists
through the report on this event.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem gaussian_mode_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) {A : Set (Point d)} {a δ : ℝ}, MeasurableSet A →
      (∀ x ∈ A, M.mass x < a) → 0 < δ → δ < r 12 →
      (runLaw M.toSamplerData n).real {ω |
        a ≤ currentMass M n ω (stopIndex M.toSamplerData n ω δ) ∧
        ∀ i, live M.toSamplerData n ω (stopIndex M.toSamplerData n ω δ) i ∉ A} ≤
        C / Real.sqrt (population n)^p +
          exp (-(c * (population n * M.prior.real A * log (1 / δ)))) := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨c,hc,h⟩ := gaussian_mode_minor M
  refine ⟨c/4,by positivity,fun p hp => ?_⟩
  obtain ⟨C,hC,hb⟩ := hit_failure_bound S (RefreshSchedule.gaussian_reversible M)
    zero_le_one (by norm_num : (1:ℝ) < 2) p hp
  refine ⟨C,hC,?_⟩
  intro n A a δ hA hs hδ hd
  obtain ⟨hjk,hk,hstop⟩ := rare_time_window M n hδ hd
  have hu := modeMiss_bound (b := c * M.prior.real A) hA hs
    (fun {q} hq hq' => h hA (fun x hx => (hs x hx).trans_le hq) hq') n hjk
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    (add_le_add (hb n) (hu.trans (exp_le_exp.mpr ?_))))
  · intro ω hw
    rcases le_or_gt (r 1) (S.currentMass n ω (completed n 2)) with hx|hx
    · exact Or.inl hx
    · apply Or.inr
      apply modeMiss_antitone S hs (hstop ω)
      refine ⟨hx,?_,?_⟩
      · rw [RefreshSchedule.gaussian_currentMass]
        exact hw.1
      · rw [RefreshSchedule.gaussian_live]
        exact hw.2
  · linarith only [mul_le_mul_of_nonneg_left hk (mul_nonneg hc.le
      (show 0 ≤ M.prior.real A from measureReal_nonneg))]

theorem gaussian_mode_sufficient {A : ℕ → Set (Point d)} {a δ : ℕ → ℝ}
    (hA : ∀ n, MeasurableSet (A n))
    (hs : ∀ᶠ n in atTop, ∀ x ∈ A n, M.mass x < a n)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hscale : Tendsto (fun n => population n * M.prior.real (A n) * log (1 / δ n)) atTop atTop)
    (hcut : Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) < a n}) atTop (𝓝 0)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∀ i, live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∉ A n})
      atTop (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := gaussian_mode_bound M
  obtain ⟨C,_,hu⟩ := h 1 one_pos
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hh := hcut.add (((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C).add
    (tendsto_exp_neg_atTop_nhds_zero.comp (hscale.const_mul_atTop hc)))
  simp only [add_zero,Function.comp_apply] at hh
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hh
  filter_upwards [hs,hd.eventually_lt_const (show 0 < r 12 from exp_pos _)] with n hs' hn
  have hb := hu n (hA n) hs' (hδ n) hn
  rw [pow_one] at hb
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans (add_le_add le_rfl hb))
  intro ω hw
  rcases lt_or_ge (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))) (a n) with hl|hl
  · exact Or.inl hl
  · exact Or.inr ⟨hl,hw⟩

end ParticleReview.Shrinking
