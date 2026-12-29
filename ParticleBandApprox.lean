module

public import ParticleBandErrors
public import ParticleBandResponseStep
public import ParticleBandDriftRegion

/-! # Approximation by initial labels and centered births

On a fixed number of sweeps the probability of early clearance vanishes.
The integrated drift and the uniform one-step response estimate then
suffice to approximate the discounted total on the count scale. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d) (J : ℕ) {a : ℕ → ℝ}

def bandDiscounted (b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :=
  bandDamping M x J * (population n *
    (b - gridTotal (.gaussian M) (rankMark M b) n ω (completed n J))) / sqrt (population n * b)

private theorem error_event {α ε η : ℝ} {n : ℕ}
    (hα : 0 < α) (he : 0 < ε)
    (h : (bandCost M J (fun k => bandDriftGap M x (a k) k) n +
          α * bandCost M J (fun k => bandLiveGap M (a k) k) n + 2 * J) /
         sqrt (population n * a n) ≤ ε * η) :
    (runLaw M.toSamplerData n).real {ω | ε ≤
      ((∑ i ∈ Finset.range (completed n J), |bandDriftGap M x (a n) n ω i|) +
       α * (∑ i ∈ Finset.range (completed n J), |bandLiveGap M (a n) n ω i|) + 2 * J) /
        sqrt (population n * a n)} ≤ η := by
  let μ := runLaw M.toSamplerData n
  let L := fun i ω => |bandLiveGap M (a n) n ω i|
  let D := fun i ω => |bandDriftGap M x (a n) n ω i|
  let A := Finset.range (completed n J)
  have hi (i) (_ : i ∈ A) : Integrable (D i) μ := (bandDriftGap_integrable ..).abs
  have hj (i) (_ : i ∈ A) : Integrable (L i) μ := (bandLiveGap_integrable ..).abs
  let F := fun ω => ((∑ i ∈ A, D i ω) + α * (∑ i ∈ A, L i ω) + 2 * J) /
    sqrt (population n * a n)
  have hF : Integrable F μ :=
    (((integrable_finsetSum _ hi).add ((integrable_finsetSum _ hj).const_mul α)).add
      (integrable_const _)).div_const _
  have hp (ω) : 0 ≤ F ω := by unfold F D L; positivity
  apply le_of_mul_le_mul_left _ he
  apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hp) hF ε).trans
  unfold F
  have hDL : Integrable (fun ω => (∑ i ∈ A, D i ω) + α * (∑ i ∈ A, L i ω)) μ :=
    (integrable_finsetSum _ hi).add ((integrable_finsetSum _ hj).const_mul α)
  rw [integral_div,integral_add hDL (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_add (integrable_finsetSum _ hi)
      ((integrable_finsetSum _ hj).const_mul α),integral_const_mul,
    integral_finsetSum _ hi,integral_finsetSum _ hj]
  exact h

theorem band_fixed_approx (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop)
    (hd : Tendsto (fun n => bandCost M J (fun k => bandDriftGap M x (a k) k) n /
      sqrt (population n * a n)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B) (hl : ∀ᶠ n in atTop,
      bandCost M J (fun k => bandLiveGap M (a k) k) n ≤ B * sqrt (population n * a n))
    {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω | ε ≤
      |bandDiscounted M x J (a n) n ω - bandSource M x (a n) J n ω|} ≤ η := by
  let α := ε * (η/2) / 3 / (B+1)
  have hα : 0 < α := by unfold α; positivity
  have hc : α * B ≤ ε * (η/2) / 3 := by
    apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hα.le).trans_eq
    exact div_mul_cancel₀ _ (by positivity : B+1 ≠ 0)
  have hp : 0 < ε * (η/2) / 3 := by positivity
  obtain ⟨C,_,hC⟩ := Peak.envelope M J ha hs
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [Peak.large_cut hs,ha.eventually_le_const (exp_pos (-(J:ℝ))),hl,hC,
    ((tendsto_sqrt_atTop.comp hN).const_div_atTop C).eventually_le_const (half_pos hη),
    (band_response_step M x J hα),hd.eventually_le_const hp,
    ((tendsto_sqrt_atTop.comp hs).const_div_atTop (2 * (J:ℝ))).eventually_le_const hp]
    with n hn hv hL henv hprob hstep hD hw
  have hN' : 0 < population n := by unfold population; positivity
  have hr : 0 < sqrt (population n * a n) := sqrt_pos.mpr (mul_pos hN' hn.1)
  obtain ⟨U,hU,hb,hu,_⟩ := henv
  have hcap : L2Cap (runLaw M.toSamplerData n) U C := ⟨_,hU,hb,fun _ => le_rfl⟩
  have hbad := (Small.cap_exception hcap (sqrt_pos.mpr hN')).trans hprob
  have hbudget := error_event M x J (a := a) (n := n) hα he (η := η/2) (by
    rw [add_div,add_div]
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL hα.le) hr.le
    rw [← mul_assoc,mul_div_cancel_right₀ _ hr.ne'] at hh
    change 2 * (J:ℝ) / sqrt (population n * a n) ≤ _ at hw
    linarith only [hD,hw,hh,hc])
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hbad hbudget).trans_eq (add_halves η)))
  intro ω hω
  refine or_iff_not_imp_left.mpr fun h' => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  apply le_trans hω
  have hU' : U ω < sqrt (population n) := lt_of_not_ge h'
  have hq := (hu ω hU' _ le_rfl).1
  exact band_linear M x ω hq hn.1.le hv hstep

end ParticleReview.Shrinking
