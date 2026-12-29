module

public import ParticleModerateCompensated
public import ParticleModerateBracket
public import BackwardNoiseCLT

/-! # Quadratic exponential asymptotics of G2T.49

At any deterministic terminal time and for a bounded Borel test,
the full Gaussian-walk source has the same quadratic coefficient as
its central limit law. Initialization remains part of this coefficient.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Moderate

variable {d : ℕ} (M : Model d) {h : ℕ → ℝ} {t : ℝ}

def birthCurve (t : ℝ) (f : Point d → ℝ) (n j : ℕ) :=
  backward M ((j+1 : ℕ) / population n) t f

theorem backward_row (t : ℝ) (f : Point d → ℝ) :
    backwardNoise M t f = fun n => rowSource M.toSamplerData n
      (backward M 0 t f) (birthCurve M t f n) (completed n t) := by
  funext n ω
  have hN : 0 < population n := by unfold population; positivity
  have hs := Real.sqrt_pos.mpr hN
  let D := M.toSamplerData
  let g := backward M 0 t f
  let S := ∑ j ∈ Finset.range (completed n t), birthInnovation D n j (birthCurve M t f n j) ω
  change sqrt (population n)*((∑ i : Label n, g (ω.1 i))/population n -
    ∫ x, g x ∂D.prior) + S/sqrt (population n) =
    ((∑ i : Label n, (g (ω.1 i) - ∫ x, g x ∂D.prior)) + S) / sqrt (population n)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    show (Fintype.card (Label n):ℝ) = population n by simp [Label,population]]
  field_simp
  rw [Real.sq_sqrt hN.le]
  ring

theorem backward_mgf (hh : Scale h) (ht : 0 ≤ t)
    (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (∀ n, Measurable (backwardNoise M t f n)) ∧
    QuadraticMGF (runLaw M.toSamplerData) h (backwardNoise M t f) (xiCov M t f t f) := by
  rw [backward_row]
  let D := M.toSamplerData
  let g := backward M 0 t f
  let F := birthCurve M t f
  obtain ⟨m,hm⟩ := M.minimum_zero
  obtain ⟨mg,⟨C,bg⟩,_⟩ := backward_testCurve M hm
    (fun a k _ _ => M.tau_eq_massAngularTrace hm a k) ht le_rfl f hf bf
  have hg : Measurable g := mg 0 ⟨le_rfl,ht⟩
  have b0 : ∀ x, |g x| ≤ C := bg 0 ⟨le_rfl,ht⟩
  have hC := (abs_nonneg _).trans (b0 0)
  let B := 2*C+(C*C+C*C)+|priorCov D g|
  have hb : 2*C ≤ B := by unfold B; exact (le_add_of_nonneg_right
    (by positivity : 0 ≤ C*C+C*C)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hv : |priorCov D g| ≤ B := le_add_of_nonneg_left (by positivity)
  have hc : C*C+C*C ≤ B := (le_add_of_nonneg_left
    (by positivity : 0 ≤ 2*C)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hN (n) : 0 < population n := by unfold population; positivity
  have hk (n) : (completed n t:ℝ) ≤ population n*t := Nat.floor_le (mul_nonneg (hN n).le ht)
  have hj (n j) (hu : j < completed n t) : ((j+1:ℕ):ℝ)/population n ∈ Icc 0 t :=
    ⟨div_nonneg (by positivity) (hN n).le,(div_le_iff₀' (hN n)).mpr
      ((Nat.cast_le.mpr (Nat.succ_le_of_lt hu)).trans (hk n))⟩
  have mf (n j) (hu : j < completed n t) : Measurable (F n j) := mg _ (hj n j hu)
  have bF (n j) (hu : j < completed n t) : ∀ x, |F n j x| ≤ C := bg _ (hj n j hu)
  have hr (n) := row_control D n hg b0 hb hv hc (hk n) (mf n) (bF n)
  have hs := compensated_rows D hh ht hg b0 hb hv hc mf bF
  refine ⟨fun n => (hr n).1,quadratic_of_compensated hh hs (fun n => (hr n).1)
    (mul_nonneg (by positivity) ((abs_nonneg _).trans hv))
    (fun n => (hr n).2.1) (fun n => (hr n).2.2) ?_⟩
  intro δ hd
  simpa only [rowBracket,priorCov,← sub_sub,D,g,F,birthCurve] using
    backward_bracket_exponential M ht f hf bf hd

end ParticleReview.Moderate
