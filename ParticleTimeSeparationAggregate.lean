module

public import ParticleTimeSeparationWitness

/-! # A polynomial estimate for total separation

Induct on dimension. If B is the preceding bound at ratio 16L, take
M = 128LB, width 1/M and gain 1/(8B). Mixing with a ball of radius
1/(2dM) at weight 1/(2M) pays a fraction (4dM²)⁻ᵈ. The new polynomial
P = M(4dM²)ᵈ simultaneously bounds the loss and sets the reciprocal
travel error permitted by the induction.
-/

@[expose] public section
noncomputable section
open NestedSampling Finset
namespace ParticleReview.Shrinking

namespace SeparationChain

private theorem pay_travel {P L δ S T H η : ℝ} (hP : 0 < P) (hL : 1 ≤ L)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (ht : T ≤ L*S)
    (hη : η ≤ P⁻¹) (hδ : δ*P = 8*L)
    (h : δ*S ≤ 2*H + (2*η + δ/(8*L))*T) : S ≤ P*H := by
  have hl := zero_lt_one.trans_le hL
  have he : (2*η + δ/(8*L))*P ≤ 3 := by
    rw [add_mul,mul_assoc,div_mul_eq_mul_div,hδ,div_self (by positivity : 8*L ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_right hη hP.le,inv_mul_cancel₀ hP.ne']
  linarith only [mul_le_mul_of_nonneg_right h hP.le,
    mul_le_mul_of_nonneg_right he hT,congrArg (fun x : ℝ => x*S) hδ,
    ht,mul_le_mul_of_nonneg_right hL hS,hS]

private theorem large_denominator {d : ℕ} (hd : 0 < d) {M : ℝ} (hM : 1 ≤ M) :
    M ≤ M * (4*d*M^2)^d := by
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h4 : 1 ≤ 4*(d:ℝ) := by linarith only [h]
  exact le_mul_of_one_le_right (zero_le_one.trans hM)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h4 (one_le_pow₀ hM)))

private theorem step {d : ℕ} (C : SeparationChain (d+1)) {B L M P : ℝ}
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hM : M = 128*L*B)
    (hP : P = M * (4*((d+1:ℕ):ℝ)*M^2)^(d+1))
    (hη : C.η ≤ P⁻¹) (ht : C.t C.r-C.t C.l ≤ L*C.mass C.l C.r)
    (ih : ∀ D : SeparationChain d, D.η ≤ B⁻¹ →
      D.t D.r-D.t D.l ≤ 16*L*D.mass D.l D.r → D.mass D.l D.r ≤ B*D.H) :
    C.mass C.l C.r ≤ P*C.H := by
  have hl := zero_lt_one.trans_le hL
  have hb := zero_lt_one.trans_le hB
  have hm : 128 ≤ M := by linarith only [hM,one_le_mul_of_one_le_of_one_le hL hB]
  have hm' : 0 < M := by linarith only [hm]
  have hmp : M ≤ P := by
    rw [hP]
    exact large_denominator (Nat.succ_pos d) (by linarith only [hm])
  have hp := hm'.trans_le hmp
  let θ := M⁻¹
  let γ := (8*B)⁻¹
  let δ := 8*L/P
  have ht₀ : 0 < θ := by unfold θ; positivity
  have ht' : θ ≤ 1/2 := by
    unfold θ
    rw [← one_div,div_le_div_iff₀ hm' (by norm_num)]
    linarith only [hm]
  have hg : 0 < γ := by unfold γ; positivity
  have hmixed : θ/2 * (8*L) ≤ γ/4 := by
    unfold θ γ
    field_simp
    linarith only [hM]
  have hδ : δ = (θ/2*(θ/(2*((d+1:ℕ):ℝ))))^(d+1) * (γ/2) := by
    have hpart : θ/2*(θ/(2*((d+1:ℕ):ℝ))) = (4*((d+1:ℕ):ℝ)*M^2)⁻¹ := by
      unfold θ
      field_simp
      ring
    rw [hpart,inv_pow]
    unfold δ γ
    rw [hP]
    field_simp
    linarith only [hM]
  have hδ' : δ ≤ γ := by
    unfold δ γ
    field_simp
    linarith only [hmp,hM,one_le_mul_of_one_le_of_one_le hL hB]
  have he : C.η ≤ M⁻¹ := hη.trans (by
    simpa only [one_div] using one_div_le_one_div_of_le hm' hmp)
  have hw := C.shortWitness_of_project hL hB (congrArg Inv.inv hM) rfl he ih
  have hh := C.blocks_bound (Nat.succ_pos d) hL ht₀ ht' hg hmixed hδ hδ' hw
  exact pay_travel hp hL (C.mass_nonneg le_rfl le_rfl)
    (sub_nonneg.mpr (C.mono C.ne.le)) ht hη (div_mul_cancel₀ _ hp.ne') hh

end SeparationChain

/-- A dimension-dependent monomial controls the total separation
whenever the travel discount is at most its reciprocal. Here H is any
nonnegative upper bound on the individual deficits in (5). -/
theorem time_separation_aggregate_chain (d : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ k : ℕ, ∀ L : ℝ, 1 ≤ L → ∀ C : SeparationChain d,
      C.η ≤ (A*L^k)⁻¹ →
      C.t C.r - C.t C.l ≤ L * C.mass C.l C.r →
      C.mass C.l C.r ≤ A*L^k*C.H := by
  induction d with
  | zero =>
    refine ⟨1,le_rfl,0,fun L _ C _ _ => ?_⟩
    have hz : C.mass C.l C.r = 0 := by
      refine sum_eq_zero fun i hi => ?_
      apply le_antisymm _ (C.nonneg i hi)
      by_contra! hup
      have h := C.unit i hi hup
      rw [Subsingleton.elim (C.n i) (0 : Point 0),norm_zero] at h
      exact zero_ne_one h
    simpa only [hz,pow_zero,one_mul] using C.hH
  | succ d ih =>
    obtain ⟨A,hA,k,ih⟩ := ih
    let Z := 128*A*16^k
    have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hA) (one_le_pow₀ (by norm_num))
    let D := d+1
    refine ⟨Z * (4*(D:ℝ)*Z^2)^D,hZ.trans (SeparationChain.large_denominator
      (Nat.succ_pos d) hZ), k+1 + ((k+1)*2)*D,?_⟩
    intro L hL C hη ht
    let B := A*(16*L)^k
    have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hA
      (one_le_pow₀ (by linarith only [hL]))
    have hM : Z*L^(k+1) = 128*L*B := by
      unfold Z B
      rw [mul_pow,pow_succ]
      ring
    refine C.step hL hB hM ?_ hη ht (ih (16*L) (by linarith only [hL]))
    rw [pow_add L (k+1) ((k+1)*2*D),pow_mul L ((k+1)*2) D,pow_mul L (k+1) 2]
    change _ = _ * (4*(D:ℝ) * (Z*L^(k+1))^2)^D
    rw [mul_pow Z _ 2,← mul_assoc (4*(D:ℝ)),mul_pow (4*(D:ℝ)*Z^2)]
    ring

end ParticleReview.Shrinking
