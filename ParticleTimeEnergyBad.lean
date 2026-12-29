module

public import ParticleTimeEnergyKernel
public import ParticleTimeEnergyStep

/-! # Strict records with insufficient energy decrease

A record near the live maximum energy pays the proposal probability
of the prescribed band. A birth above the band pays the Metropolis
probability of a large increase, whether or not it sets a record.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {E f : Point d → ℝ} {C R w : ℝ}

/-- The density comparison may lose an integrable function of the
attempted displacement. Its mean enters the final bound. -/
theorem time_energy_bad_weight (hE : Measurable E) (hC : 0 ≤ C)
    (hf₀ : ∀ g, 0 ≤ f g) (hfi : Integrable f M.proposal)
    (hfc : (∫ g, f g ∂M.proposal) ≤ C)
    (hp : ∀ x y, E x < E y → M.p y ≤ M.p x * (f (y-x) * exp (E x - E y)))
    (n : ℕ) (hw : (M.T:ℝ)*exp (population n) ≤ w)
    (hs : ∀ x e, R ≤ e → M.proposal.real {g | E (x+g) ∈ Icc (e-w) (e+w)} ≤ exp (-population n)) :
    EnergyBad M E n R w ((M.T:ℝ)*(1+C)*exp (-population n)) := by
  intro j A hA hR
  have hT : 0 < (M.T:ℝ) := Nat.cast_pos.mpr M.T_pos
  have hw₀ : 0 ≤ w := (by positivity : 0 ≤ (M.T:ℝ)*exp (population n)).trans hw
  have hband := time_energy_band_birth M hE (exp_pos _).le hs n j A hA hR
  have hhigh := time_energy_birth_weight M hE hC hf₀ hfi hfc hp hw₀ n j A hA
  have hu : exp (-(w/(M.T:ℝ))) ≤ exp (-population n) := by
    apply exp_le_exp.mpr
    apply neg_le_neg
    exact (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans
      ((le_div_iff₀' hT).mpr hw))
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hband (hhigh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (M.T:ℝ)*C))
      measureReal_nonneg))).trans_eq (by ring)))
  rintro ω ⟨hω,hL,hl⟩
  rcases le_or_gt (E (birth M.toSamplerData n ω (j+1))) (timeEnergyMax M E n ω j + w) with h|h
  · exact Or.inl ⟨hω,hL,hl,h⟩
  exact Or.inr ⟨hω,h⟩

/-- Constant density comparison on uphill moves. -/
theorem time_energy_bad (hE : Measurable E) (hC : 0 ≤ C)
    (hp : ∀ x y, E x < E y → M.p y ≤ M.p x * (C * exp (E x - E y)))
    (n : ℕ) (hw : (M.T:ℝ)*exp (population n) ≤ w)
    (hs : ∀ x e, R ≤ e → M.proposal.real {g | E (x+g) ∈ Icc (e-w) (e+w)} ≤ exp (-population n)) :
    EnergyBad M E n R w ((M.T:ℝ)*(1+C)*exp (-population n)) :=
  time_energy_bad_weight M hE hC (f := fun _ => C) (fun _ => hC)
    (integrable_const _) (by simp) hp n hw hs

end ParticleReview.Shrinking
