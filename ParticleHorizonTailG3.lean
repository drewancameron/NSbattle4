module

public import ParticleHorizonTailCLT
public import ParticleG3Evidence

/-! # Founder estimates on the entire late run

The survivor mean correction in the completed score removes the
increment of a locally constant mark exactly. Consequently one
clearance controls both slots of the fitted covariance at every later
event, without any upper bound on those indices.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f g : Point d → ℝ}
  {b c c' B D H : ℝ}

/-- The founder score freezes even when the newborn moves, since its
mark, the deleted mark and all the survivors' marks coincide. -/
theorem totalScore_eq_of_cut (hcut : ∀ x, M.mass x < r b → f x = c)
    {n : ℕ} {ω : Noise M.toSamplerData n} {j k : ℕ}
    (hj : S.currentMass n ω j < r b) (hk : j ≤ k) (a : Label n) :
    totalScore S n k a ω f = totalScore S n j a ω f := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hm := (S.antitone_currentMass n ω hk).trans_lt hj
    have hl (i : Label n) := hcut _ ((S.mass_live_le_currentMass n ω k i).trans_lt hm)
    have hd := (S.mass_deleted_succ n ω k).trans_lt hm
    have hn := hcut _ ((S.mass_birth_le_deleted n ω k).trans_lt hd)
    have hs : survivorMean S n k ω f = c := by
      simpa only [survivorMean,hl] using survivorMean_const S n k ω c
    have he : familySurvivor S n k a ω f = c * familySurvivorCount S n k a ω := by
      simp only [familySurvivor,familySurvivorCount,hl]
      rw [mul_comm, Finset.sum_mul]
    apply Eq.trans _ ih
    rw [← sub_eq_zero,totalScore_succ_sub,hs,hn,hcut _ hd,he]
    ring

/-- The two slots may use distinct event indices. -/
def lateCov (f g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (j k : ℕ) : ℝ :=
  (∑ a, totalScore S n j a ω f * totalScore S n k a ω g) / population n

/-- Simultaneous convergence of the fitted covariance over all pairs
of indices after the fixed comparison horizon. -/
theorem lateCov_uniform (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ D)
    (hcut : ∀ x, M.mass x < r b → f x = c)
    (hcut' : ∀ x, M.mass x < r b → g x = c') (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ∃ j k, completed n H ≤ j ∧ completed n H ≤ k ∧
      ε ≤ |lateCov S f g n ω j k - g3Target S .total f .total g H H|})
      atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := hit_failure_bound S hrev hb hH 1 (by decide)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  let A := fun n => {ω | r b ≤ S.currentMass n ω (completed n H)}
  have ha : Tendsto (fun n => runLaw M.toSamplerData n (A n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => (runLaw M.toSamplerData n).real (A n)) atTop (𝓝 0) := by
      simp only [pow_one] at hC
      exact squeeze_zero (fun _ => measureReal_nonneg) hC
        ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C)
    have hl := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at hl
    exact hl.congr fun _ => ofReal_measureReal
  have hp := g3Covariance_pair S hrev (hb.trans hH.le) .total .total hf hg bf bg
  have hl := ha.add (hp.rowL2.prob ε hε)
  rw [zero_add] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
  intro n
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  rintro ω ⟨j,k,hj,hk,hbad⟩
  by_cases hm : r b ≤ S.currentMass n ω (completed n H)
  · exact Or.inl hm
  right
  have ht : S.currentMass n ω (completed n H) < r b := lt_of_not_ge hm
  simp only [lateCov,totalScore_eq_of_cut S hcut ht hj,
    totalScore_eq_of_cut S hcut' ht hk] at hbad
  let t : ClockInterval H := ⟨H,hb.trans hH.le,le_rfl⟩
  exact hbad.trans ((le_ciSup (hp.1 n ω) (t,t)).trans (le_abs_self _))

/-- The variance fit is evaluated on the actual row at the selected
index, even when the selection rule uses future data. -/
theorem lateCov_consistent (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hcut : ∀ x, M.mass x < r b → f x = c)
    {J : ∀ n, Noise M.toSamplerData n → ℕ}
    (hJ : ∀ᶠ n in atTop, ∀ ω, completed n H ≤ J n ω) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |lateCov S f f n ω (J n ω) (J n ω) - scheduledTotalVariance S H f|})
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (lateCov_uniform S hrev hb hH hf bf hf bf hcut hcut ε hε) (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hJ] with n hn
  exact measure_mono fun ω hω => ⟨_,_,hn ω,hn ω,hω⟩

end ParticleReview.Shrinking
