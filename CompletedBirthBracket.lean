module

public import BoundaryTrim
public import BirthBracketLimit

/-! # Birth covariance given the completed event history -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

/-- On the single-site tie event the survivor prediction is independent of the
fresh order, even when different victim labels are chosen. -/
theorem survivorBirthMean_eq_of_mass_injOn (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ)
    (hinj : InjOn M.mass (recordedSites M.toSamplerData n ω k))
    (o p : OrderCode n) (f : Point d → ℝ) :
    survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) o f =
      survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) p f := by
  let D := M.toSamplerData
  let X := live D n ω k
  let i := victim D X o
  let j := victim D X p
  have hL : M.likelihood (X i) = M.likelihood (X j) :=
    le_antisymm (ProofPlan.victim_min D X o j) (ProofPlan.victim_min D X p i)
  have hmass : M.mass (X i) = M.mass (X j) := by
    apply le_antisymm <;> apply le_of_not_gt
    · exact fun h => (M.likelihood_lt_iff_mass_lt _ _).2 h |>.ne hL
    · exact fun h => (M.likelihood_lt_iff_mass_lt _ _).2 h |>.ne hL.symm
  have hsite : X i = X j := hinj (live_mem_recordedSites D n ω k i)
    (live_mem_recordedSites D n ω k j) hmass
  let g := walkTest D (D.likelihood (X j)) f
  have hsum (a : Label n) :
      ∑ b, g (X (a.succAbove b)) = (∑ l, g (X l)) - g (X a) := by
    rw [Fin.sum_univ_succAbove (fun l => g (X l)) a]
    ring
  change (∑ b, walkTest D (D.likelihood (X i)) f (X (i.succAbove b))) / _ =
    (∑ b, g (X (j.succAbove b))) / _
  rw [hsite]
  change (∑ b, g (X (i.succAbove b))) / _ = _
  rw [hsum, hsum, hsite]

/-- Fixing the fresh order makes the survivor prediction measurable from the
initial sample and the first k completed event blocks. -/
theorem measurable_fixedOrder_survivorBirthMean (D : SamplerData d) (n k : ℕ)
    (o : OrderCode n) (f : Point d → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Measurable[completedFiltration D n k] (fun ω => survivorBirthMean D (live D n ω k) o f) := by
  let patch (ω : Noise D n) : Noise D n := (ω.1, fun j => if j = k then (o, (ω.2 j).2) else ω.2 j)
  have hpatch : Measurable[completedFiltration D n k, deletionSigma D n k] patch := by
    apply measurable_comap_iff.mpr
    let lift := fun h : (Label n → Point d) × (Fin k → EventNoise D n) => (h.1, h.2, o)
    have hmeas : Measurable lift := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    have he : ProofPlan.deletionHistory D n k ∘ patch = lift ∘ completedHistory D n k := by
      funext ω
      simp [lift, patch, ProofPlan.deletionHistory, completedHistory,
        fun j : Fin k => j.isLt.ne]
    rw [he]
    exact hmeas.comp (comap_measurable _)
  have hl (i : ℕ) (hi : i ≤ k) (ω : Noise D n) : live D n (patch ω) i = live D n ω i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [live, ih (Nat.le_of_succ_le hi), patch, ite_eq_right (Nat.lt_of_succ_le hi).ne]
  have h := (borelBirthLaw D n k f hf hb).1.comp hpatch
  change Measurable[completedFiltration D n k] (fun ω =>
    survivorBirthMean D (live D n (patch ω) k) ((patch ω).2 k).1 f) at h
  simpa [hl k le_rfl, patch] using h

/-- In the smooth model, the deletion-history covariance is already a version
of the conditional innovation cross moment given the completed cloud history. -/
theorem condExp_birthInnovation_mul_completed_of_model (M : Model d) (n k : ℕ)
    (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hbg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    let D := M.toSamplerData
    (runLaw D n)[birthInnovation D n k f * birthInnovation D n k g | completedFiltration D n k]
      =ᵐ[runLaw D n] birthPredictableCov D n k f g := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let o := (decodeOrder n).symm (Equiv.refl _)
  let F (u : Point d → ℝ) (ω : Noise D n) := survivorBirthMean D (live D n ω k) o u
  have hfg : ∃ C : ℝ, ∀ x, |(f*g) x| ≤ C := by
    obtain ⟨B, hB⟩ := hbf
    obtain ⟨C, hC⟩ := hbg
    exact ⟨B*C, fun x => (abs_mul (f x) (g x)).trans_le
      (mul_le_mul (hB x) (hC x) (abs_nonneg _) ((abs_nonneg _).trans (hB x)))⟩
  have hmeas : Measurable[completedFiltration D n k] (F (f*g) - F f * F g) :=
    (measurable_fixedOrder_survivorBirthMean D n k o _ (hf.mul hg) hfg).sub
      ((measurable_fixedOrder_survivorBirthMean D n k o _ hf hbf).mul
        (measurable_fixedOrder_survivorBirthMean D n k o _ hg hbg))
  have heq : (F (f*g) - F f * F g) =ᵐ[μ] birthPredictableCov D n k f g := by
    filter_upwards [ae_injOn_mass_recordedSites M n] with ω hω
    have h := survivorBirthMean_eq_of_mass_injOn M n ω k (hω k) o (ω.2 k).1
    simp only [F, Pi.sub_apply, Pi.mul_apply, birthPredictableCov, D, h]
  have hi : Integrable (birthPredictableCov D n k f g) μ :=
    integrable_condExp.congr (condExp_birthInnovation_mul D n k f g hf hg hbf hbg)
  exact (condExp_birthInnovation_mul_completed D n k f g hf hg hbf hbg).trans
    (condExp_of_aestronglyMeasurable' ((completedFiltration D n).le k)
      (hmeas.stronglyMeasurable.aestronglyMeasurable.congr heq) hi)

/-- All finite completed sums of conditional cross moments agree with the
deletion-order bracket on one row event, also for deterministic event-dependent tests. -/
theorem ae_sum_birthPredictableCov_completed (M : Model d) (n : ℕ)
    (f g : ℕ → Point d → ℝ) (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k))
    (hbf : ∀ k, ∃ C : ℝ, ∀ x, |f k x| ≤ C) (hbg : ∀ k, ∃ C : ℝ, ∀ x, |g k x| ≤ C) :
    let D := M.toSamplerData
    ∀ᵐ ω ∂runLaw D n, ∀ K : ℕ,
      (∑ k ∈ Finset.range K, (runLaw D n)[birthInnovation D n k (f k) *
        birthInnovation D n k (g k) | completedFiltration D n k] ω) =
      ∑ k ∈ Finset.range K, birthPredictableCov D n k (f k) (g k) ω := by
  filter_upwards [ae_all_iff.mpr (fun k => condExp_birthInnovation_mul_completed_of_model
    M n k (f k) (g k) (hf k) (hg k) (hbf k) (hbg k))] with ω hω
  exact fun K => Finset.sum_congr rfl fun k _ => hω k

/-- The predictable cross variation in the completed-event filtration, divided
by the population, converges uniformly in row probability for fixed bounded
continuous tests. The sum through time t includes births 1 through ⌊Nt⌋. -/
theorem completedBirthBracketLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : Point d →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H,
      ε ≤ |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) f g) -
        (∑ k ∈ Finset.range (completed n t), (runLaw D n)[birthInnovation D n k f *
          birthInnovation D n k g | completedFiltration D n k] ω) / population n|}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (birthPredictableBracketLLN M hH f g hε) (fun _ => bot_le)
  intro n
  apply measure_mono_ae
  filter_upwards [ae_sum_birthPredictableCov_completed M n (fun _ => f) (fun _ => g)
    (fun _ => f.continuous.measurable) (fun _ => g.continuous.measurable)
    (fun _ => ⟨_, f.norm_coe_le_norm⟩) (fun _ => ⟨_, g.norm_coe_le_norm⟩)]
    with ω heq
  rintro ⟨t, ht⟩
  exact ⟨t, Or.inr ((heq (completed n t)) ▸ ht)⟩

end NestedSampling
