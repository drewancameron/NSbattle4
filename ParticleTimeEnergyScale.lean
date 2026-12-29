module

public import ParticleTimeVolumeScale
import all ParticleTimeVolumeScale

/-! # Exponential widths and lengths for a high energy crossing -/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking

theorem time_energy_width {δ : ℕ → ℝ} {ρ D C T : ℝ} (hδ : ∀ n, 0 < δ n)
    (hr : 0 < ρ) (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (hD : 0 < D) (hC : 0 < C) (hT : 0 < T) :
    ∀ᶠ n in atTop, let N := population n
      let l := n+2+(n+2)+holdLength n (δ n)+(n+2+(n+2))+1
      (holdLength n (δ n):ℝ) * (C*exp (-N)) ≤ 1/2 ∧
      ∃ k : ℕ, (((k*l:ℕ):ℝ)+1)*(T*exp N) ≤ exp ((D+10)*N) ∧
        exp (-(k:ℝ)*exp (-D*N)) ≤ exp (-exp N) := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [volume_rows D hD hC (m := fun n => holdLength n (δ n))
    (holdLength_bound hδ (mesh_hold_scale hδ hr hρ)),
    (tendsto_exp_atTop.comp ht).eventually_ge_atTop (3*T)] with n hn hT'
  intro N l
  obtain ⟨hm,k,hk,he⟩ := hn
  have hn : 0 < N := by unfold N population; positivity
  refine ⟨hm,k,?_,exp_le_exp.mpr ?_⟩
  · let m := n+2+(n+2)+holdLength n (δ n)+1
    have hl : ((k*l:ℕ):ℝ) ≤ 2*((k*m:ℕ):ℝ) := by
      have hle : l ≤ 2*m := by unfold l m; omega
      exact_mod_cast (Nat.mul_le_mul_left k hle).trans_eq (mul_left_comm k 2 m)
    have hk' : ((k*l:ℕ):ℝ)+1 ≤ 3 * exp ((D+6)*N) := by
      linarith only [hl,show ((k*m:ℕ):ℝ) ≤ exp ((D+6)*N) from hk,
        one_le_exp (by positivity : 0 ≤ (D+6)*N)]
    have ht' : 3*T ≤ exp (3*N) := (show 3*T ≤ exp N from hT').trans
      (exp_le_exp.mpr (by linarith only [hn]))
    refine (mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ T*exp N)).trans ?_
    rw [show 3*exp ((D+6)*N)*(T*exp N) = exp ((D+6)*N)*(3*T)*exp N by ring]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht' (exp_pos _).le) (exp_pos N).le).trans_eq ?_
    rw [← exp_add,← exp_add]; congr 1; ring
  · have h0 : -exp N/(2*N^2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) (by positivity)
    have hd : exp N ≤ exp N / exp (-N) :=
      le_div_self (exp_pos _).le (exp_pos _) (exp_le_one_iff.mpr (by linarith))
    change exp N / exp (-N) - (k:ℝ)*exp (-D*N)/2 ≤ -exp N/(2*N^2) at he
    linarith only [he,h0,hd,exp_pos N]

/-- The error probabilities for a given exponential horizon are smaller
than the tolerance needed in the moment argument. -/
theorem time_energy_leak {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) :
    ∀ᶠ n in atTop, let N := population n
      N*exp (-exp N) + (⌊exp (a*N)⌋₊:ℝ) * (C*exp (-exp N) + exp (-exp N)) ≤
        exp (-exp N/(2*N^2)) := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1,
    (tendsto_exp_atTop.comp ht).eventually_ge_atTop (C+2),
    ((tendsto_exp_div_pow_atTop 1).comp ht).eventually_ge_atTop (2*(a+2))] with n h1 hc he
  intro N
  have hn : 0 < N := zero_lt_one.trans_le h1
  have hm : 2*(a+2)*N ≤ exp N := (le_div_iff₀ hn).mp (by simpa using he)
  have hN : N ≤ exp N := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp N)
  have he1 := one_le_exp (by positivity : 0 ≤ a*N)
  have hle : N + (⌊exp (a*N)⌋₊:ℝ)*(C+1) ≤ exp ((a+2)*N) := by
    have hb := mul_le_mul_of_nonneg_right (Nat.floor_le (exp_pos (a*N)).le)
      (by positivity : 0 ≤ C+1)
    refine le_trans (b := exp (a*N)*exp N*exp N) ?_ (by
      rw [← exp_add,← exp_add]; exact le_of_eq (by congr 1; ring))
    have h2 := mul_le_mul_of_nonneg_left (show C+2 ≤ exp N from hc) (exp_pos (a*N)).le
    have h3 := mul_le_mul_of_nonneg_left hN (exp_pos (a*N)).le
    have h4 := mul_le_mul_of_nonneg_right he1 hn.le
    linarith only [hb,h2,h3,h4,he1,le_mul_of_one_le_right (exp_pos (a*N)).le (one_le_exp hn.le),
      mul_le_mul_of_nonneg_left (show 2 ≤ exp N by linarith only [show C+2 ≤ exp N from hc,hC])
        (by positivity : 0 ≤ exp (a*N)*exp N)]
  rw [show N*exp (-exp N) + (⌊exp (a*N)⌋₊:ℝ)*(C*exp (-exp N) + exp (-exp N)) =
    (N + (⌊exp (a*N)⌋₊:ℝ)*(C+1))*exp (-exp N) by ring]
  refine (mul_le_mul_of_nonneg_right hle (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,neg_div]
  have hl : exp N / (2*N^2) ≤ exp N / 2 :=
    div_le_div_of_nonneg_left (exp_pos _).le (by norm_num)
      (by nlinarith only [show 1 ≤ N from h1])
  linarith only [hm,hl]

end ParticleReview.Shrinking
