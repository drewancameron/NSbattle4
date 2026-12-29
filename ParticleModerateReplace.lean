module

public import ParticleModerateExceptional

/-! # Replacing the random variance in the compensated exponential -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Moderate

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {h : ℕ → ℝ} {X A : ∀ n, Ω n → ℝ}

def Compensated (μ : ∀ n, Measure (Ω n)) (h : ℕ → ℝ) (X A : ∀ n, Ω n → ℝ) : Prop :=
  ∀ θ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    let T := fun ω => exp (θ*h n*X n ω - θ^2/2*h n^2*A n ω)
    Integrable T (μ n) ∧ exp (-ε*h n^2) ≤ (∫ ω, T ω ∂μ n) ∧
    (∫ ω, T ω ∂μ n) ≤ exp (ε*h n^2)

theorem quadratic_of_compensated (hh : Scale h) (hm : Compensated μ h X A)
    (hx : ∀ n, Measurable (X n)) {C V : ℝ} (hc : 0 ≤ C)
    (bx : ∀ n ω, |X n ω| ≤ sqrt (population n)*C) (ba : ∀ n ω, |A n ω| ≤ C)
    (ha : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      (μ n).real {ω | δ ≤ |V-A n ω|} ≤ exp (-c*population n)) :
    QuadraticMGF μ h X V := by
  intro θ ε he
  let p := θ^2*V/2
  let η := ε/4
  have hp : 0 < η := by unfold η; positivity
  let δ := η/(θ^2/2+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hk : θ^2/2*δ ≤ η := (mul_le_mul_of_nonneg_right
    (by linarith : θ^2/2 ≤ θ^2/2+1) hd.le).trans_eq (mul_div_cancel₀ _ (by positivity))
  obtain ⟨c,hc',ha'⟩ := ha δ hd
  let T (n) (ω : Ω n) := exp (θ*h n*X n ω - θ^2/2*h n^2*A n ω)
  let U (n) (ω : Ω n) := exp (θ*h n*X n ω)
  have ht : SublinearExp T := small_exp_sum hh bx ba θ
  have hu : SublinearExp U := by
    simpa only [U,mul_zero,sub_zero] using small_exp_sum hh bx
      (A := fun _ _ => 0) (fun _ _ => abs_zero.le.trans hc) θ
  have it : ∀ᶠ n in atTop, Integrable (T n) (μ n) := (hm θ η hp).mono fun _ h => h.1
  have iu : ∀ᶠ n in atTop, Integrable (U n) (μ n) := by
    filter_upwards [hu 1 zero_lt_one] with n hn
    exact .of_bound ((hx n).const_mul (θ*h n)).exp.aestronglyMeasurable _
      (ae_of_all _ (fun ω => (abs_of_pos (exp_pos _)).le.trans (hn ω)))
  have good (n : ℕ) (ω : Ω n) (hw : |V-A n ω| < δ) :
      U n ω ≤ exp ((p+η)*h n^2)*T n ω ∧ T n ω ≤ exp ((-p+η)*h n^2)*U n ω := by
    have h1 := mul_le_mul_of_nonneg_left (abs_lt.mp hw).1.le (by positivity : 0 ≤ θ^2/2)
    have h2 := mul_le_mul_of_nonneg_left (abs_lt.mp hw).2.le (by positivity : 0 ≤ θ^2/2)
    have hi : θ^2/2*A n ω ≤ p+η := by unfold p; linarith
    have hj : p-η ≤ θ^2/2*A n ω := by unfold p; linarith
    unfold T U
    rw [← exp_add,← exp_add,exp_le_exp,exp_le_exp]
    constructor
    · linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (h n))]
    · linarith [mul_le_mul_of_nonneg_right hj (sq_nonneg (h n))]
  have upper := compare_exp hh hu (Z := T) (fun _ _ => (exp_pos _).le) iu it
    (a := p+η) hc' (ha'.mono fun n hn => (measureReal_mono
      (fun ω hw => le_of_not_gt fun hw' => (good n ω hw').1.not_gt hw)).trans hn) (p+2*η)
  have lower := compare_exp hh ht (Z := U) (fun _ _ => (exp_pos _).le) it iu
    (a := -p+η) hc' (ha'.mono fun n hn => (measureReal_mono
      (fun ω hw => le_of_not_gt fun hw' => (good n ω hw').2.not_gt hw)).trans hn) (-3*η)
  filter_upwards [iu,hm θ η hp,upper,lower,hh.absorb
    (show p + 2*η < p+ε by unfold η; linarith) 2,
    hh.absorb (show -3*η < -η by linarith) 3] with n hi htn ur lr hu' hl'
  obtain ⟨_,hl,hr⟩ := htn
  change exp (-η*h n^2) ≤ ∫ ω, T n ω ∂μ n at hl
  change (∫ ω, T n ω ∂μ n) ≤ exp (η*h n^2) at hr
  refine ⟨hi,?_,?_⟩
  · change exp ((p-ε)*h n^2) ≤ ∫ ω, U n ω ∂μ n
    by_contra! ht'
    have hle := mul_le_mul_of_nonneg_left ht'.le (exp_pos ((-p+η)*h n^2)).le
    rw [← exp_add,show (-p+η)*h n^2 + (p-ε)*h n^2 = -3*η*h n^2 by unfold η; ring] at hle
    linarith only [hl,lr,hle,hl',exp_pos (-3*η*h n^2)]
  · refine ur.trans ((add_le_add (mul_le_mul_of_nonneg_left hr (exp_pos _).le) le_rfl).trans ?_)
    rw [← exp_add,show (p+η)*h n^2 + η*h n^2 = (p+2*η)*h n^2 by ring,← two_mul]
    exact hu'

end ParticleReview.Moderate
