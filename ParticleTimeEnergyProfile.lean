module

public import ParticleTimeEnergyDefs

/-! # Sufficient conditions for controlling the live cloud

The energy E is an auxiliary function for the prior. It can ignore
some coordinates and need have no relationship to the potential V.
The last condition bounds only the part of an energy sublevel which
can improve on a starting point in a specified ball.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- A bound on the prior ratio in the direction of increasing energy.
A polynomial factor in the size of a single displacement is allowed. -/
def MeshEnergyRatio (E : Point d → ℝ) : Prop :=
  ∃ C k : ℝ, 0 ≤ C ∧ 0 ≤ k ∧ ∀ x y, E x < E y →
    M.p y ≤ M.p x * ((C * (1+‖y-x‖)^k) * exp (E x - E y))

/-- High energy intervals occupy little proposal probability,
uniformly over the location from which a proposal is made. -/
def MeshEnergyShell (E : Point d → ℝ) : Prop :=
  ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ (e w : ℝ), 1 ≤ e → 1 ≤ w → w ≤ e/2 →
    ∀ x : Point d, M.proposal.real {g | E (x+g) ∈ Icc (e-w) (e+w)} ≤
      C*w/(Real.sqrt e)^b

/-- Only a record above an initial point near the origin needs to be
covered. The enclosing sets may depend on the energy scale and row. -/
def MeshEnergyRegion (E : Point d → ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ F : ℝ, 0 < F ∧ ∀ᶠ n in atTop, ∃ S : Set (Point d),
    MeasurableSet S ∧ volume S ≠ ⊤ ∧ volume.real S ≤ exp (F*population n) ∧
    ∀ x y, ‖x‖ ≤ exp (population n) → M.likelihood x < M.likelihood y →
      E y ≤ 3*exp (B*population n) → y ∈ S

/-- A sufficient test for positive mesh time moments. -/
structure MeshEnergy (E : Point d → ℝ) : Prop where
  measurable : Measurable E
  ratio : MeshEnergyRatio M E
  shell : MeshEnergyShell M E
  region : MeshEnergyRegion M E

theorem meshEnergy_of_growth {E : Point d → ℝ} (hm : Measurable E)
    (hp : MeshEnergyRatio M E) (hs : MeshEnergyShell M E)
    (hg : ∀ B : ℝ, 0 < B → ∃ F : ℝ, 0 < F ∧ ∀ᶠ n in atTop,
      volume {x | E x ≤ 3 * exp (B * population n)} ≠ ⊤ ∧
      volume.real {x | E x ≤ 3 * exp (B * population n)} ≤ exp (F * population n)) :
    MeshEnergy M E := by
  refine ⟨hm,hp,hs,fun B hB => ?_⟩
  obtain ⟨F,hF,h⟩ := hg B hB
  refine ⟨F,hF,?_⟩
  filter_upwards [h] with n hn
  exact ⟨_,measurableSet_le hm measurable_const,hn.1,hn.2,fun _ _ _ _ he => he⟩

/-- A single exponential height suffices for every seed and every
higher energy level, for each fixed exponential half-width. -/
theorem MeshEnergyShell.high {E : Point d → ℝ} (h : MeshEnergyShell M E) {U : ℝ} (hU : 0 < U) :
    ∃ B : ℝ, 2 ≤ B ∧ U ≤ B ∧ ∀ᶠ n in atTop, ∀ x e, exp (B*population n) ≤ e →
      M.proposal.real {g | E (x+g) ∈ Icc (e-exp (U*population n)) (e+exp (U*population n))} ≤
        exp (-population n) := by
  obtain ⟨C,b,hC,hb,hs⟩ := h
  let B := 2+U+2*(U+2)/b
  have hd : 0 < 2*(U+2)/b := by positivity
  have hv : U+1 ≤ B := by unfold B; linarith
  have hg : U+2 ≤ B/2*b := by
    have h' : 2*(U+2)/b ≤ B := by unfold B; linarith
    linarith only [(div_le_iff₀ hb).mp h']
  refine ⟨B,by unfold B; linarith,by linarith,?_⟩
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_exp_atTop.comp ht).eventually_ge_atTop (max 2 C)] with n hn
  intro x e he
  let N := population n
  have hN : 0 < N := by unfold N population; positivity
  have hw : 1 ≤ exp (U*N) := one_le_exp (by positivity)
  have hc : C ≤ exp N := (le_max_right ..).trans hn
  have h2 : 2 ≤ exp N := (le_max_left ..).trans hn
  have hl : exp (U*N) ≤ e/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans ?_
    rw [← exp_add]
    refine (exp_le_exp.mpr ?_).trans he
    linarith only [mul_le_mul_of_nonneg_right hv hN.le]
  have he1 : 1 ≤ e := by linarith only [hl,hw]
  refine (hs e (exp (U*N)) he1 hw hl x).trans ?_
  rw [div_le_iff₀ (by have := zero_lt_one.trans_le he1; positivity)]
  have hlow : exp ((U+2)*N) ≤ (sqrt e)^b := by
    refine le_trans ?_ (rpow_le_rpow (sqrt_nonneg _) (sqrt_le_sqrt he) hb.le)
    rw [sqrt_eq_rpow,← exp_mul,← exp_mul,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hg hN.le]
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left hlow (exp_pos _).le))
  rw [← exp_add,← exp_add]
  exact le_of_eq (by congr 1; unfold N; ring)

end ParticleReview.Shrinking
