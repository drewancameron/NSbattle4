module

public import ParticleTimeEnergyCross
public import ParticleTimeEnergyProfile
public import ParticleTimeEnergyScale
public import ParticleTimeEnergyInitial
public import ParticleTimeEnergyWeight
public import ParticleTimeEnergyBad
public import ParticleTimeEnergyBlock

/-! # A bound on live energies through exponential horizons

One fixed exponential energy threshold works for every fixed
exponential prefix length on the event that the strict hit is later.
The two estimates concern the prior density ratio and proposal mass in
energy shells. The geometry and growth of V are unrestricted within Model.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {ρ : ℝ} {E : Point d → ℝ}

private theorem energy_uphill {f : Point d → ℝ} {C : ℝ} (hE : Measurable E) (hC : 0 ≤ C)
    (hf : ∀ g, 0 ≤ f g) (hfi : Integrable f M.proposal)
    (hfc : (∫ g, f g ∂M.proposal) ≤ C)
    (hp : ∀ x y, E x < E y → M.p y ≤ M.p x * (f (y-x) * exp (E x - E y)))
    (n j : ℕ) :
    (runLaw M.toSamplerData n).real {ω | timeEnergyMax M E n ω (j+1) >
      timeEnergyMax M E n ω j + M.T * exp (population n)} ≤ M.T * C * exp (-exp (population n)) := by
  have hT : 0 < (M.T:ℝ) := Nat.cast_pos.mpr M.T_pos
  have hu : 0 ≤ M.T * exp (population n) := by positivity
  have h := time_energy_birth_weight M hE hC hf hfi hfc hp hu n j univ MeasurableSet.univ
  rw [univ_inter,probReal_univ,mul_one,mul_div_cancel_left₀ _ hT.ne'] at h
  exact (measureReal_mono (fun ω hw => lt_of_not_ge fun he =>
    hw.not_ge (timeEnergyMax_succ_le M E n ω j hu he))).trans h

theorem firstHitTime_energy_confined (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n*δ n) atTop (𝓝 ρ))
    (hE : Measurable E) (hp : MeshEnergyRatio M E) (hs : MeshEnergyShell M E) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω |
        exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ) ∧
        ∃ j ≤ ⌊exp (a*population n)⌋₊, 3*exp (B*population n) < timeEnergyMax M E n ω j} ≤
          exp (-(exp (population n)) / (2 * population n^2)) := by
  obtain ⟨K,r,hK,hr',hp⟩ := hp
  let f (g : Point d) := K*(1+‖g‖)^r
  have hf (g : Point d) : 0 ≤ f g := by unfold f; positivity
  have hfi : Integrable f M.proposal := (energy_weight_integrable M hr').const_mul K
  let C := ∫ g, f g ∂M.proposal
  have hC : 0 ≤ C := integral_nonneg hf
  have hfc : (∫ g, f g ∂M.proposal) ≤ C := le_rfl
  have hT : 0 < (M.T:ℝ) := Nat.cast_pos.mpr M.T_pos
  obtain ⟨D,hD,hblock⟩ := time_energy_block M
  obtain ⟨B,hB,hU,hsh⟩ := MeshEnergyShell.high M hs (show 0 < D+10 by positivity)
  refine ⟨B,by linarith,fun a ha => ?_⟩
  have hi := time_energy_initial_weight M (f := f) hE hp hK hr' (fun _ => le_rfl) hB
  have hw := time_energy_width hδ hr hρ hD (show 0 < (M.T:ℝ)*(1+C) by positivity) hT
  filter_upwards [hsh,hi,hw,time_energy_leak ha (show 0 ≤ M.T*C by positivity)] with n hn hin hw' hle
  let N := population n
  let R := exp (B*N)
  let w := exp ((D+10)*N)
  let l := n+2+(n+2)+holdLength n (δ n)+(n+2+(n+2))+1
  let F := completedFiltration M.toSamplerData n
  let H := ⌊exp (a*N)⌋₊
  obtain ⟨hm,k,hkw,hk⟩ := hw'
  have hN : 0 < N := by unfold N population; positivity
  have hu : 0 ≤ M.T * exp N := by positivity
  have htw : M.T * exp N ≤ w :=
    (le_mul_of_one_le_left hu (le_add_of_nonneg_left (Nat.cast_nonneg (k*l)))).trans hkw
  have hwR : w ≤ R := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hU hN.le)
  have hb := time_energy_bad_weight M hE hC hf hfi hfc hp n htw hn
  have hdrop := hblock E hE n (hδ n) R w _ (exp_pos _) (by positivity) hm hb
  have hq : exp (-D*N) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) hN.le)
  have hcross := time_energy_cross (runLaw M.toSamplerData n) (F := fun j => F j)
    (V := timeEnergyMax M E n) (X := fun ω => stopIndex M.toSamplerData n ω (δ n)) (l := l)
    (fun _ _ h => F.mono h) (fun j => F.le j) (measurable_timeEnergyMax M hE n)
    (fun j => time_hold_survival_measurable M n j (hδ n)) hq hdrop H k hu hkw
    (energy_uphill M hE hC hf hfi hfc hp n)
  refine (measureReal_mono ?_).trans (hcross.trans (le_trans ?_ hle))
  · rintro ω ⟨hl,j,hj,hj'⟩
    refine ⟨?_,j,hj,?_⟩
    · exact Nat.floor_lt (exp_pos _).le |>.mpr hl
    · exact lt_of_le_of_lt (show R+2*w ≤ 3*R by linarith only [hwR]) hj'
  · refine add_le_add ((measureReal_mono ?_).trans hin)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hk) (Nat.cast_nonneg _))
    exact fun _ he => (le_add_of_nonneg_right (exp_pos _).le).trans_lt he

end ParticleReview.Shrinking
