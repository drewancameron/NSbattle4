module

public import ParticleSectionLocalRate
import all ParticleSectionLocalRate

/-! # The response budget is negligible on the root-population scale

At excess P log N the record bound C (1 + P log N) √N enters squared and
divided by N, leaving the square of a logarithm. One further division by
√N removes it, together with the constants and the mesh budget.
-/

@[expose] public section
noncomputable section
open NestedSampling Filter Topology
namespace ParticleReview.Growing

variable {H : ℝ}

/-- The algebraic rearrangement on one row, with √N, log N and the budget free. -/
private theorem response_budget_identity (C K E N s L b : ℝ) (hs : 0 < s) (hN : s^2 = N) :
    (4 + 2*K) * (1 / s) + 3 * (b / s) +
      (3+K) * E * (9 * C^2 * (1 / s + (2 * (L / s) + L^2 / s)) +
        (6 * C * ((1 / s + L / s) * (1 / s)) + (1 / s)^3)) =
    (4 + 2*K + 3*b + (3+K) * E * (3 * (C * (1 + L) * s) + 1)^2 / N) / s := by
  subst hN
  field_simp
  ring

theorem response_budget_small_mul (hH : 0 ≤ H) (C K P : ℝ) :
    Tendsto (fun n =>
      let N := population n
      let M := C * (1 + P * Real.log N) * Real.sqrt N
      let b := sectionBudget n (NestedSampling.completed n H) (P * Real.log N)
      (4 + 2*K + 3*b + (3+K) * Real.exp (2*H) * (3*M+1)^2 / N) / Real.sqrt N)
      atTop (𝓝 0) := by
  have hi : Tendsto (fun n => 1 / Real.sqrt (population n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp pop_top)
  have l1 : Tendsto (fun n => P * Real.log (population n) / Real.sqrt (population n))
      atTop (𝓝 0) := by
    simpa only [pow_one,mul_div_assoc,mul_zero] using (log_root_small 1).const_mul P
  have l2 : Tendsto (fun n => (P * Real.log (population n))^2 / Real.sqrt (population n))
      atTop (𝓝 0) := by
    simpa only [mul_pow,mul_div_assoc,mul_zero] using (log_root_small 2).const_mul (P^2)
  have h := ((hi.const_mul (4 + 2*K)).add ((sectionBudget_small hH P).const_mul 3)).add
    ((((hi.add ((l1.const_mul 2).add l2)).const_mul (9 * C^2)).add
      ((((hi.add l1).mul hi).const_mul (6 * C)).add (hi.pow 3))).const_mul
        ((3+K) * Real.exp (2*H)))
  simp only [mul_zero,add_zero,zero_pow (by decide : (3:ℕ) ≠ 0)] at h
  refine h.congr fun n => ?_
  have hn := pop_positive n
  exact response_budget_identity C K (Real.exp (2*H)) (population n)
    (Real.sqrt (population n)) (P * Real.log (population n))
    (sectionBudget n (NestedSampling.completed n H) (P * Real.log (population n)))
    (Real.sqrt_pos.mpr hn) (Real.sq_sqrt hn.le)

theorem response_budget_small (hH : 0 ≤ H) (C K : ℝ) :
    Tendsto (fun n =>
      let N := population n
      let M := C * (1 + Real.log N) * Real.sqrt N
      let b := sectionBudget n (NestedSampling.completed n H) (1 * Real.log N)
      (4 + 2*K + 3*b + (3+K) * Real.exp (2*H) * (3*M+1)^2 / N) / Real.sqrt N)
      atTop (𝓝 0) := by
  simpa only [one_mul] using response_budget_small_mul hH C K 1

end ParticleReview.Growing
