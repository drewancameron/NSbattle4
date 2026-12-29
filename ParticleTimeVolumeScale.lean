module

public import ParticleTimeVolumeSurvival
import all ParticleTimeFreeFar

/-! # An exponential number of blocks suffices on bounded initial volumes

Use a volume drop exp(-N). The two preparatory phases together cost
at most a constant times N in log probability. The population exponent
in the number of blocks can therefore be chosen independently of the
size of the log likelihood.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking

private theorem volume_factorial {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ n, exp (-D*population n) ≤
      (((n+2).factorial:ℝ)*(b/(2*population n))^(n+2))^2 / (2*population n) := by
  have hl := log_nonpos (by have := hb.1; positivity : 0 ≤ b/2) (by linarith [hb.2])
  refine ⟨4-2*log (b/2),by linarith,fun n => ?_⟩
  have hn : 0 < population n := by unfold population; positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le (free_far_factorial (n := n) hb) 2) (by positivity))
  apply (le_log_iff_exp_le (by positivity)).mp
  rw [log_div (by positivity) (by positivity : (2*population n) ≠ 0),log_pow,log_exp,Nat.cast_ofNat]
  linarith only [log_le_sub_one_of_pos (by positivity : 0 < 2*population n)]

private theorem volume_rows (D : ℝ) (hD : 0 < D) {C : ℝ} (hC : 0 < C)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in atTop, ((n+2+(n+2)+m n+1:ℕ):ℝ) ≤ population n^(3/2:ℝ)) :
    ∀ᶠ n in atTop,
      (m n:ℝ) * (C * exp (-(population n))) ≤ 1/2 ∧
      ∃ k : ℕ, ((k*(n+2+(n+2)+m n+1):ℕ):ℝ) ≤ exp ((D+6)*population n) ∧
        exp (population n) / exp (-(population n)) - (k:ℝ)*exp (-D*population n)/2 ≤
          -(exp (population n)) / (2 * population n^2) := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [hm,ht.eventually_ge_atTop 2,
    ((tendsto_exp_div_pow_atTop 2).comp ht).eventually_ge_atTop (max 1 (2*C))] with n hn h2 he
  let N := population n
  have h1 : 1 ≤ N := one_le_two.trans h2
  have hp := zero_lt_one.trans_le h1
  have hel := (le_div_iff₀ (by positivity : 0 < N^2)).mp he
  have hs : N^2 ≤ exp N := (le_mul_of_one_le_left (by positivity) (le_max_left 1 (2*C))).trans hel
  have hl : ((n+2+(n+2)+m n+1:ℕ):ℝ) ≤ N^2 :=
    hn.trans ((rpow_le_rpow_of_exponent_le h1 (by norm_num : (3:ℝ)/2 ≤ 2)).trans_eq (rpow_two N))
  have he2 : 2 ≤ exp N := h2.trans ((le_self_pow₀ h1 (by decide : 2 ≠ 0)).trans hs)
  constructor
  · have h : (m n:ℝ) ≤ N^2 := (Nat.cast_le.mpr (by omega : m n ≤ n+2+(n+2)+m n+1)).trans hl
    rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) two_pos]
    linarith only [hel,mul_le_mul_of_nonneg_left h hC.le,
      mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (2*C)) (sq_nonneg N)]
  let k := ⌈exp ((D+4)*N)⌉₊
  refine ⟨k,?_,?_⟩
  · have hk : (k:ℝ) ≤ exp ((D+5)*N) := by
      have h := Nat.ceil_lt_add_one (exp_pos ((D+4)*N)).le
      rw [show (D+5)*N = (D+4)*N + N by ring,exp_add]
      exact h.le.trans (by linarith only [one_le_exp (by positivity : 0 ≤ (D+4)*N),
        mul_le_mul_of_nonneg_left he2 (exp_pos ((D+4)*N)).le])
    rw [Nat.cast_mul]
    refine (mul_le_mul hk (hl.trans hs) (Nat.cast_nonneg _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    unfold N
    congr 1
    ring
  · have hk : exp (4*N) ≤ (k:ℝ)*exp (-D*N) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil (exp ((D+4)*N))) (exp_pos _).le)
      rw [← exp_add,exp_le_exp]
      exact le_of_eq (by ring)
    have ha : exp N / (2*N^2) ≤ exp N := div_le_self (exp_pos _).le
      (by nlinarith only [le_self_pow₀ h1 (by decide : 2 ≠ 0), h1])
    have hb : exp N ≤ (exp N)^2 := le_self_pow₀ (one_le_two.trans he2) (by decide)
    have h4 : 4 ≤ (exp N)^2 := by nlinarith only [he2]
    rw [show exp (4*N) = (exp N)^4 by rw [← exp_nat_mul]; norm_num] at hk
    change exp N / exp (-N) - (k:ℝ)*exp (-D*N)/2 ≤ -exp N / (2*N^2)
    rw [exp_neg N,div_inv_eq_mul,neg_div]
    linarith only [hk,ha,hb,mul_le_mul_of_nonneg_right h4 (sq_nonneg (exp N))]

/-- Apply a drop-or-stop bound to all histories with initial volume at
most exp(N). The exceptional probability absorbs any exp(O(N log N)). -/
theorem time_volume_rows {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {ρ : ℝ}
    (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (V : ∀ n, Noise M.toSamplerData n → ℕ → ℝ)
    (hm : ∀ n j, Measurable[completedFiltration M.toSamplerData n j] (fun ω => V n ω j))
    (ha : ∀ n ω, Antitone (V n ω)) (hn : ∀ n ω j, 0 ≤ V n ω j)
    (h : ∃ b ∈ Ioc (0:ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ (u : ℝ), 0 < u → (holdLength n δ:ℝ) * (C * u) ≤ 1/2 →
      ∀ (j : ℕ) (A : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n j] A →
      (∀ ω ∈ A, j < stopIndex M.toSamplerData n ω δ) →
      let l := n+2+(n+2)+holdLength n δ+1
      ((((n+2).factorial:ℝ)*(b/(2*population n))^(n+2))^2 / (2 * population n)) *
        (runLaw M.toSamplerData n).real A ≤ (runLaw M.toSamplerData n).real
          (A ∩ {ω | stopIndex M.toSamplerData n ω δ ≤ j+l ∨ V n ω (j+l) ≤ V n ω j - u})) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | V n ω 0 ≤ exp (population n) ∧
        exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤
          exp (-(exp (population n)) / (2 * population n^2)) := by
  obtain ⟨b,hb,C,hC,hb'⟩ := h
  obtain ⟨D,hD,hq⟩ := volume_factorial hb
  refine ⟨D+6,by positivity,?_⟩
  filter_upwards [volume_rows D hD hC (m := fun n => holdLength n (δ n))
    (holdLength_bound hδ (mesh_hold_scale hδ hr hρ))] with n hn'
  obtain ⟨hu,k,hk,he⟩ := hn'
  let l := n+2+(n+2)+holdLength n (δ n)+1
  let F := completedFiltration M.toSamplerData n
  have hq' : exp (-D*population n) ∈ Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le)
      (by unfold population; positivity))⟩
  have hs := time_volume_survival (runLaw M.toSamplerData n) (F := fun j => F j)
    (V := V n) (X := fun ω => stopIndex M.toSamplerData n ω (δ n)) (l := l)
    (fun _ _ h => F.mono h) (fun j => F.le j) (hm n) (fun j => time_hold_survival_measurable M n j (hδ n)) (ha n) (hn n)
    (exp_pos (-(population n))) hq' (fun j A hA hx =>
      (mul_le_mul_of_nonneg_right (hq n) measureReal_nonneg).trans
        (hb' n (hδ n) _ (exp_pos _) hu j A hA hx)) (exp (population n)) k
  refine (measureReal_mono ?_).trans (hs.trans (exp_le_exp.mpr he))
  exact fun _ hw => ⟨hw.1,Nat.cast_lt.mp (hk.trans_lt hw.2)⟩

end ParticleReview.Shrinking
