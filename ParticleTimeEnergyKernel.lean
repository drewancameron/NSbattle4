module

public import ParticleTimeEnergyDefs
public import ParticleTimeWideStep
import all KernelComparison
import RefreshGaussianRows
import CopyMultiplicity

/-! # Energy increases and record births near the live energy maximum

Charge each attempt for leaving the range that is safe with the remaining
attempts. For an energy increase the charge comes from Metropolis acceptance.
For a strict likelihood record in a narrow energy band it comes from the raw
proposal probability. Both bounds hold at every deletion threshold.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- With `j` attempts left, `D j` is the set of safe states.
Only an accepted move outside the next set needs a charge. -/
private theorem energy_walk_bound (r : ℝ) {B : Set (Point d)} (hm : MeasurableSet B)
    (D : ℕ → Set (Point d)) (hD : ∀ j, D (j+1) ⊆ D j) (h0 : D 0 ⊆ Bᶜ)
    {b : ℝ} (hb : 0 ≤ b)
    (hstep : ∀ j, ∀ y ∈ D (j+1), ∃ F : Point d → ℝ, Integrable F M.proposal ∧
      (∫ e, F e ∂M.proposal) ≤ b ∧ (∀ e, 0 ≤ F e) ∧
      ∀ e, y+e ∉ D j → massAcceptance M r y (y+e) ≤ F e)
    (x : Point d) (hx : x ∈ D M.T) :
    replacementTest M r (B.indicator (fun _ => 1)) x ≤ M.T * b := by
  let f := B.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hm
  have bf (y) : |f y| ≤ 1 := by by_cases h : y ∈ B <;> simp [f,h]
  suffices ∀ (j : ℕ) (y : Point d), y ∈ D j → (attemptTest M r)^[j] f y ≤ j*b from
    this M.T x hx
  intro j
  induction j with
  | zero =>
    intro y hy
    have he : y ∉ B := h0 hy
    simp [f,he]
  | succ j ih =>
    intro y hy
    obtain ⟨F,hF,hbF,hpF,haF⟩ := hstep j y hy
    let g := (attemptTest M r)^[j] f
    have hg := abs_iterate_attemptTest_le M r j bf
    have hi := integrable_attemptPayoff M r (measurable_iterate_attemptTest M r j hf) hg y
    rw [Function.iterate_succ_apply',attemptTest_eq_integral]
    calc
      _ ≤ ∫ e, (j:ℝ)*b + F e ∂M.proposal := by
        apply integral_mono hi ((integrable_const _).add hF)
        intro e
        let a := massAcceptance M r y (y+e)
        have ha : a ∈ Icc (0:ℝ) 1 := massAcceptance_mem_Icc ..
        change a * g (y+e) + (1-a) * g y ≤ (j:ℝ) * b + F e
        have hstay : (1-a)*g y ≤ (1-a)*(j*b) :=
          mul_le_mul_of_nonneg_left (ih y (hD j hy)) (sub_nonneg.mpr ha.2)
        by_cases he : y+e ∈ D j
        · have hgo : a*g (y+e) ≤ a*(j*b) := mul_le_mul_of_nonneg_left (ih _ he) ha.1
          linarith only [hgo,hstay,hpF e]
        have hgo : a*g (y+e) ≤ F e :=
          (mul_le_of_le_one_right ha.1 ((le_abs_self _).trans (hg _))).trans (haF _ he)
        exact add_le_add hgo (hstay.trans (mul_le_of_le_one_left
          (by positivity) (sub_le_self _ ha.1))) |>.trans_eq (add_comm ..)
      _ ≤ _ := by
        rw [integral_add (integrable_const _) hF,integral_const,probReal_univ,one_smul,
          Nat.cast_succ,add_mul,one_mul]
        exact add_le_add le_rfl hbF

variable {E f : Point d → ℝ} {C a : ℝ}

private theorem energy_above (hE : Measurable E) (hC : 0 ≤ C)
    (hf₀ : ∀ g, 0 ≤ f g) (hfi : Integrable f M.proposal)
    (hfc : (∫ g, f g ∂M.proposal) ≤ C)
    (hp : ∀ x y, E x < E y → M.p y ≤ M.p x * (f (y-x) * exp (E x - E y)))
    (ha : 0 ≤ a) (r : ℝ) (x : Point d) {t : ℝ} (hx : E x ≤ t) :
    replacementTest M r ({y | t + a < E y}.indicator (fun _ => 1)) x ≤
      (M.T:ℝ) * C * exp (-(a/(M.T:ℝ))) := by
  have ht : 0 < (M.T:ℝ) := Nat.cast_pos.mpr M.T_pos
  let s := a / (M.T:ℝ)
  have hs : 0 ≤ s := div_nonneg ha ht.le
  let D (j : ℕ) := {y | E y + j*s ≤ t+a}
  have hd (j : ℕ) : D (j+1) ⊆ D j := by
    intro y hy
    change E y + (j:ℝ)*s ≤ _
    change E y + ((j+1:ℕ):ℝ)*s ≤ _ at hy
    rw [Nat.cast_succ] at hy
    linarith only [hy,hs]
  have h0 : D 0 ⊆ {y | t + a < E y}ᶜ := by
    intro y hy
    exact not_lt.mpr (by simpa [D] using hy)
  have hx' : x ∈ D M.T := by
    change E x + M.T * (a / (M.T:ℝ)) ≤ t + a
    rw [mul_div_cancel₀ _ ht.ne']
    exact add_le_add hx le_rfl
  rw [mul_assoc]
  refine energy_walk_bound M r (measurableSet_lt measurable_const hE) D hd h0
    (by positivity) ?_ x hx'
  intro j y hy
  refine ⟨fun g => f g * exp (-s),hfi.mul_const _,?_,
    fun e => mul_nonneg (hf₀ e) (exp_pos _).le,?_⟩
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hfc (exp_pos _).le
  intro e he
  have hj : E y + ((j+1:ℕ):ℝ)*s ≤ t+a := hy
  rw [Nat.cast_succ] at hj
  have hbad : t+a < E (y+e) + (j:ℝ)*s := lt_of_not_ge he
  have hu : E y + s < E (y+e) := by linarith only [hj,hbad]
  have hu' := (le_add_of_nonneg_right hs).trans_lt hu
  unfold massAcceptance
  split
  · refine (min_le_right ..).trans (((div_le_iff₀' (M.p_pos y)).mpr (hp _ _ hu')).trans ?_)
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hu])) (hf₀ e)
  · exact mul_nonneg (hf₀ e) (exp_pos _).le

/-- A rise of more than `a` needs an accepted increase of more than
`a/T` in at least one attempt. The density bound is needed only uphill. -/
theorem time_energy_kernel_weight (hE : Measurable E) (hC : 0 ≤ C)
    (hf₀ : ∀ g, 0 ≤ f g) (hfi : Integrable f M.proposal)
    (hfc : (∫ g, f g ∂M.proposal) ≤ C)
    (hp : ∀ x y, E x < E y → M.p y ≤ M.p x * (f (y-x) * exp (E x - E y)))
    (ha : 0 ≤ a) (r : ℝ) (x : Point d) :
    replacementTest M r ({y | E x + a < E y}.indicator (fun _ => 1)) x ≤
      (M.T:ℝ) * C * exp (-(a/(M.T:ℝ))) :=
  energy_above M hE hC hf₀ hfi hfc hp ha r x le_rfl

theorem time_energy_kernel_of_le (hE : Measurable E) (hC : 0 ≤ C)
    (hp : ∀ x y, E x < E y → M.p y ≤ M.p x * (C * exp (E x - E y)))
    (ha : 0 ≤ a) (r : ℝ) (x : Point d) :
    replacementTest M r ({y | E x + a < E y}.indicator (fun _ => 1)) x ≤
      (M.T:ℝ) * C * exp (-(a/(M.T:ℝ))) :=
  time_energy_kernel_weight M hE hC (f := fun _ => C) (fun _ => hC)
    (integrable_const _) (by simp) hp ha r x

private theorem energy_birth_bound (hE : Measurable E) (B : ℝ → ℝ → Set (Point d))
    (hB : MeasurableSet {p : (ℝ × ℝ) × Point d | p.2 ∈ B p.1.1 p.1.2})
    (n j : ℕ) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    {b : ℝ} (h : ∀ ω ∈ A, ∀ r i, replacementTest M r
      ((B (timeEnergyMax M E n ω j) (highest M n ω j)).indicator (fun _ => 1))
      (live M.toSamplerData n ω j i) ≤ b) :
    (runLaw M.toSamplerData n).real (A ∩ {ω |
      birth M.toSamplerData n ω (j+1) ∈ B (timeEnergyMax M E n ω j) (highest M n ω j)}) ≤
      b * (runLaw M.toSamplerData n).real A := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let X (ω : Noise D n) := (timeEnergyMax M E n ω j,highest M n ω j)
  let U (ω : Noise D n) := B (X ω).1 (X ω).2
  let G := {ω | birth D n ω (j+1) ∈ U ω}
  let f (ω : Noise D n) := (U ω).indicator (fun _ => (1:ℝ))
  have hb (ω y) : |f ω y| ≤ 1 := by by_cases hy : y ∈ U ω <;> simp [f,hy]
  have hD := (deletionSigma_le_completed_succ D n j).trans ((completedFiltration D n).le _)
  have hA' : MeasurableSet[deletionSigma D n j] A := completed_le_deletionSigma D n j _ hA
  have hL : Measurable[completedFiltration D n j] (fun ω => highest M n ω j) :=
    measurable_timeEnergyMax M (E := M.likelihood) D.likelihood_measurable n j
  have hX : Measurable[deletionSigma D n j] X :=
    ((measurable_timeEnergyMax M hE n j).prodMk hL).mono (completed_le_deletionSigma D n j) le_rfl
  have hG : MeasurableSet G := hB.preimage
    ((hX.mono hD le_rfl).prodMk ((measurable_birth_at_completion D n j).mono
      ((completedFiltration D n).le _) le_rfl))
  have hI : Integrable (G.indicator (1 : Noise D n → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hG
  have ht : MeasurableSet[(deletionSigma D n j).prod inferInstance]
      {p : Noise D n × Point d | p.2 ∈ U p.1} :=
    hB.preimage ((hX.comp measurable_fst).prodMk measurable_snd)
  have hc := condExp_seedBirth (RefreshSchedule.gaussian M) n j
    (fun w _ => f w) (fun _ => measurable_const.indicator ht) (fun w _ => hb w)
  simp only [RefreshSchedule.gaussian_birth] at hc
  rw [← integral_indicator_one ((hD _ hA').inter hG),← Set.indicator_indicator,
    integral_indicator (hD _ hA'),← setIntegral_condExp hD hI hA',
    mul_comm _ (μ.real A),← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae integrable_condExp.integrableOn (integrable_const _)
  filter_upwards [ae_restrict_of_ae hc,ae_restrict_mem (hD _ hA')] with ω hω hw
  have hm : MeasurableSet (U ω) := hB.preimage (measurable_const.prodMk measurable_id)
  have hf : Measurable (f ω) := measurable_const.indicator hm
  refine hω.le.trans ?_
  simp only [seedBirthMean,RefreshSchedule.gaussian_live,RefreshSchedule.gaussian_moves,
    refreshProduct_gaussian_eq_replacementTest M _ _ hf (hb ω)]
  apply (div_le_iff₀ (by positivity : 0 < (n+1:ℝ))).mpr
  exact (Finset.sum_le_sum (g := fun _ : Fin (n+1) => b)
    (fun _ _ => h ω hw _ _)).trans_eq (by simp [mul_comm])

/-- An increase above the largest live energy is measured on the
original run law, conditional on any completed event. -/
theorem time_energy_birth_weight (hE : Measurable E) (hC : 0 ≤ C)
    (hf₀ : ∀ g, 0 ≤ f g) (hfi : Integrable f M.proposal)
    (hfc : (∫ g, f g ∂M.proposal) ≤ C)
    (hp : ∀ x y, E x < E y → M.p y ≤ M.p x * (f (y-x) * exp (E x - E y)))
    (ha : 0 ≤ a) (n j : ℕ) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A) :
    (runLaw M.toSamplerData n).real (A ∩ {ω |
      timeEnergyMax M E n ω j + a < E (birth M.toSamplerData n ω (j+1))}) ≤
      (M.T:ℝ) * C * exp (-(a/(M.T:ℝ))) * (runLaw M.toSamplerData n).real A := by
  refine energy_birth_bound M hE (fun t _ => {y | t + a < E y})
    (measurableSet_lt (measurable_fst.fst.add_const a) (hE.comp measurable_snd)) n j A hA ?_
  exact fun ω _ r i => energy_above M hE hC hf₀ hfi hfc hp ha r _ (le_timeEnergyMax M E n ω j i)

theorem time_energy_birth_of_le (hE : Measurable E) (hC : 0 ≤ C)
    (hp : ∀ x y, E x < E y → M.p y ≤ M.p x * (C * exp (E x - E y)))
    (ha : 0 ≤ a) (n j : ℕ) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A) :
    (runLaw M.toSamplerData n).real (A ∩ {ω |
      timeEnergyMax M E n ω j + a < E (birth M.toSamplerData n ω (j+1))}) ≤
      (M.T:ℝ) * C * exp (-(a/(M.T:ℝ))) * (runLaw M.toSamplerData n).real A :=
  time_energy_birth_weight M hE hC (f := fun _ => C) (fun _ => hC)
    (integrable_const _) (by simp) hp ha n j A hA

/-- Special case for a prior density proportional to `exp (-E)`. -/
theorem time_energy_kernel (hE : Measurable E)
    (hp : ∀ x y, M.p y ≤ M.p x * exp (E x - E y))
    (ha : 0 ≤ a) (r : ℝ) (x : Point d) :
    replacementTest M r ({y | E x + a < E y}.indicator (fun _ => 1)) x ≤
      (M.T:ℝ) * exp (-(a/(M.T:ℝ))) := by
  simpa only [mul_one] using time_energy_kernel_of_le M hE zero_le_one
    (fun x y _ => by simpa only [one_mul] using hp x y) ha r x

/-- Single-birth energy tail when the density comparison has constant one. -/
theorem time_energy_birth (hE : Measurable E)
    (hp : ∀ x y, M.p y ≤ M.p x * exp (E x - E y))
    (ha : 0 ≤ a) (n j : ℕ) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A) :
    (runLaw M.toSamplerData n).real (A ∩ {ω |
      timeEnergyMax M E n ω j + a < E (birth M.toSamplerData n ω (j+1))}) ≤
      (M.T:ℝ) * exp (-(a/(M.T:ℝ))) * (runLaw M.toSamplerData n).real A := by
  simpa only [mul_one] using time_energy_birth_of_le M hE zero_le_one
    (fun x y _ => by simpa only [one_mul] using hp x y) ha n j A hA

/-- A strict likelihood record cannot be inherited from a surviving
label. A uniform raw proposal bound for the band therefore suffices,
even if the seed is already in the band. -/
theorem time_energy_band_birth {q w R : ℝ} (hE : Measurable E) (hq : 0 ≤ q)
    (hp : ∀ x e, R ≤ e → M.proposal.real {g | E (x+g) ∈ Icc (e-w) (e+w)} ≤ q)
    (n j : ℕ) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hR : ∀ ω ∈ A, R ≤ timeEnergyMax M E n ω j) :
    (runLaw M.toSamplerData n).real (A ∩ {ω |
      highest M n ω j < M.likelihood (birth M.toSamplerData n ω (j+1)) ∧
      E (birth M.toSamplerData n ω (j+1)) ∈ Icc (timeEnergyMax M E n ω j - w)
        (timeEnergyMax M E n ω j + w)}) ≤
      (M.T:ℝ) * q * (runLaw M.toSamplerData n).real A := by
  let B := fun t m => {y | m < M.likelihood y ∧ E y ∈ Icc (t-w) (t+w)}
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hB : MeasurableSet {p : (ℝ × ℝ) × Point d | p.2 ∈ B p.1.1 p.1.2} :=
    (measurableSet_lt measurable_fst.snd (hL.comp measurable_snd)).inter
      ((measurableSet_le (measurable_fst.fst.sub_const w) (hE.comp measurable_snd)).inter
        (measurableSet_le (hE.comp measurable_snd) (measurable_fst.fst.add_const w)))
  refine energy_birth_bound M hE B hB n j A hA ?_
  intro ω hw r i
  let t := timeEnergyMax M E n ω j
  let U := B t (highest M n ω j)
  have hm : MeasurableSet U := hB.preimage
    ((measurable_const (a := (t,highest M n ω j))).prodMk measurable_id)
  have hs : live M.toSamplerData n ω j i ∈ Uᶜ := fun h =>
    h.1.not_ge (le_timeEnergyMax M M.likelihood n ω j i)
  refine energy_walk_bound M r hm (fun _ => Uᶜ) (fun _ => Subset.rfl)
    Subset.rfl hq ?_ _ hs
  intro _ y _
  let W := {g | E (y+g) ∈ Icc (t-w) (t+w)}
  have hW : MeasurableSet W :=
    (hE.comp (measurable_const_add y)) measurableSet_Icc
  refine ⟨W.indicator (1 : Point d → ℝ),(integrable_const (1:ℝ)).indicator hW,
    (integral_indicator_one hW).le.trans (hp y t (hR ω hw)),
    fun _ => indicator_nonneg (fun _ _ => zero_le_one) _,?_⟩
  intro g hg
  have he : g ∈ W := (not_not.mp (show ¬ y+g ∉ U from hg)).2
  rw [indicator_of_mem he]
  exact (massAcceptance_mem_Icc M r y (y+g)).2

end ParticleReview.Shrinking
