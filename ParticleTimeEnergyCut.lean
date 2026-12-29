module

public import ParticleTimeEnergyRegion
import all ParticleTimeMomentLower
import ParticleAdaptiveOracle
import CutoffDynamics

/-! # Confinement only above an initial likelihood

It suffices to confine live points whose likelihood strictly exceeds
that of some point in the initial ball. Every strict record qualifies
as soon as that ball contains a single initial label. The spatial second
moment controls the probability of missing the ball altogether.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {ρ : ℝ}

private theorem energy_initial_le_highest (n : ℕ) (ω : Noise M.toSamplerData n)
    (i : Label n) (j : ℕ) :
    M.likelihood (ω.1 i) ≤ highest M n ω j := by
  have h : M.likelihood (ω.1 i) ≤ M.likelihood (live M.toSamplerData n ω j i) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let D := M.toSamplerData
      let v := victim D (live D n ω j) (ω.2 j).1
      refine ih.trans ?_
      by_cases he : i = v
      · rw [he,live,Function.update_self]
        exact likelihood_deleted_le_birth D n ω j
      rw [live,Function.update_of_ne he]
  exact h.trans (Finset.le_sup' (fun a => M.likelihood (live M.toSamplerData n ω j a))
    (Finset.mem_univ i))

private theorem energy_cut_records {S : Set (Point d)} (n : ℕ) (ω : Noise M.toSamplerData n)
    (h₀ : ∃ i, ‖ω.1 i‖ ≤ exp (population n))
    (m : ℕ) (h : ∀ j ≤ m, ∀ i, (∃ x : Point d, ‖x‖ ≤ exp (population n) ∧
      M.likelihood x < M.likelihood (live M.toSamplerData n ω j i)) →
        live M.toSamplerData n ω j i ∈ S) :
    regionRecords M S n ω m = 0 := by
  obtain ⟨i,hi⟩ := h₀
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [regionRecords,ih (fun j hj => h j (hj.trans (Nat.le_succ m))),zero_add]
    apply ite_eq_right
    rintro ⟨hrec,hout⟩
    let D := M.toSamplerData
    let v := victim D (live D n ω m) (ω.2 m).1
    have hv := h (m+1) le_rfl v
    unfold v at hv
    rw [live,Function.update_self] at hv
    exact hout (hv ⟨ω.1 i,hi,(energy_initial_le_highest M n ω i m).trans_lt hrec⟩)

/-- At a positive mesh ratio, only those labels above the cut determined
by the initial ball need to stay in the prescribed region. -/
theorem firstHitTime_mesh_cut (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) {F : ℝ} (hF : 0 < F) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ S : Set (Point d), MeasurableSet S →
      volume S ≠ ⊤ → volume.real S ≤ exp (F*population n) →
      (runLaw M.toSamplerData n).real {ω |
        exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ) ∧
        (∃ i, ‖ω.1 i‖ ≤ exp (population n)) ∧
        ∀ j ≤ ⌊exp (a*population n)⌋₊, ∀ i, (∃ x : Point d, ‖x‖ ≤ exp (population n) ∧
          M.likelihood x < M.likelihood (live M.toSamplerData n ω j i)) →
          live M.toSamplerData n ω j i ∈ S} ≤
          exp (-(exp (population n)) / (2 * population n^2)) := by
  obtain ⟨a,ha,h⟩ := firstHitTime_mesh_no_records M hδ hr hρ hF
  refine ⟨a,ha,?_⟩
  filter_upwards [h] with n hn
  intro S hS hfin hsize
  refine (measureReal_mono ?_).trans (hn S hS hfin hsize)
  exact fun ω hw => ⟨hw.1,energy_cut_records M n ω hw.2.1 _ hw.2.2⟩

/-- The cost of missing the initial ball uses only the second moment
of the prior and independent initialization. -/
theorem time_energy_miss :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real
      {ω | ¬ ∃ i, ‖ω.1 i‖ ≤ exp (population n)} ≤ exp (-(population n)^2) := by
  let C := ∫ x, ‖x‖^2 ∂M.prior
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_exp_atTop.comp hN).eventually_ge_atTop C] with n hn
  let A := {x : Point d | ‖x‖ ≤ exp (population n)}
  have h : M.prior.real Aᶜ ≤ exp (-(population n)) := by
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg ‖x‖)
      (oraclePrior_secondMoment M) ((exp (population n))^2)
    refine (measureReal_mono ?_).trans (((le_div_iff₀' (by positivity :
      0 < (exp (population n))^2)).mpr (hm.trans hn)).trans_eq ?_)
    · intro x hx
      have hx' : ¬ ‖x‖ ≤ exp (population n) := hx
      exact pow_le_pow_left₀ (exp_pos _).le (le_of_not_ge hx') 2
    · rw [Function.comp_apply,exp_neg]
      field_simp
  have he : {ω : Noise M.toSamplerData n | ¬ ∃ i, ‖ω.1 i‖ ≤ exp (population n)} =
      {ω | ∀ i, ω.1 i ∉ A} := by
    ext ω
    simp [A]
  rw [he,time_seed_miss M n]
  refine (pow_le_pow_left₀ measureReal_nonneg h (n+2)).trans_eq ?_
  rw [← exp_nat_mul,show ((n+2:ℕ) : ℝ) = population n by simp [population]]
  congr 1
  ring

end ParticleReview.Shrinking
