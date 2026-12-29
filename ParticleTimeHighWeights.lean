module

public import ParticleTimeClosureDefs

/-! # Rescaling fitted masses and Gaussian coefficients above the mesh

Relative consistency of the mass suffices for the rank multiplier. For
the evidence multiplier, the population powers cancel exactly and leave
a power of the shrinking tolerance times evidence. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

private theorem high_evidence_pos : 0 < M.evidence := by
  simpa only [one_mul] using meshMass_pos M one_pos

/-- The fitted mass diverges, and its power gives the same asymptotic
scale as the corresponding power of the deterministic mass. -/
theorem high_ratio (hδ : ∀ n, 0 < δ n)
    (hb : Tendsto (fun n => population n * δ n) atTop atTop) (u : ℕ → Ioi (0:ℝ))
    (hu : Tendsto (fun n => (u n).val / (population n * δ n)) atTop (𝓝 M.evidence))
    (a : ℝ) :
    Tendsto (fun n => (u n).val) atTop atTop ∧
      Tendsto (fun n => (population n * δ n * M.evidence)^a / (u n).val^a) atTop (𝓝 1) := by
  have hr (n) : 0 < population n * δ n := mul_pos (by unfold population; positivity) (hδ n)
  have he := high_evidence_pos M
  refine ⟨(hu.pos_mul_atTop he hb).congr fun n => div_mul_cancel₀ _ (hr n).ne',?_⟩
  have hf := (tendsto_const_nhds (x := M.evidence)).div hu he.ne'
  rw [div_self he.ne'] at hf
  have h := hf.rpow_const (p := a) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h
  refine h.congr fun n => ?_
  change (M.evidence / ((u n).val / (population n * δ n)))^a = _
  rw [div_div_eq_mul_div,mul_comm M.evidence,Real.div_rpow (mul_pos (hr n) he).le
    (show 0 < (u n).val from (u n).property).le]

/-- After rescaling, the Gaussian coefficient before the evidence fit is
exactly one when d = 4b and converges to zero for d > 4b. -/
theorem high_evidence_weight (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hdim : 4*M.b ≤ (d:ℝ)) :
    let p := peakExponent M
    Tendsto (fun n => (population n * δ n * M.evidence)^((1:ℝ)/2-p) *
      ((population n)^p / Real.sqrt (population n))) atTop (𝓝 (if p = 1/2 then 1 else 0)) := by
  intro p
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : p ≤ 1/2 := (div_le_iff₀ hd').mpr (by linarith only [hdim])
  have hf : Tendsto (fun n => (δ n * M.evidence)^((1:ℝ)/2-p)) atTop
      (𝓝 (if p = 1/2 then 1 else 0)) := by
    rcases hp.eq_or_lt with hh | hh
    · simp only [hh,sub_self,Real.rpow_zero,ite_true]
      exact tendsto_const_nhds
    · have h := (hd.mul_const M.evidence).rpow_const
        (p := (1:ℝ)/2-p) (Or.inr (sub_pos.mpr hh).le)
      rw [zero_mul,Real.zero_rpow (sub_pos.mpr hh).ne'] at h
      rw [ite_eq_right hh.ne]
      exact h
  refine hf.congr fun n => ?_
  have hn : 0 < population n := by unfold population; positivity
  have hsq : Real.sqrt (population n) = (population n)^((1:ℝ)/2-p) * (population n)^p := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hn,sub_add_cancel]
  rw [hsq,mul_assoc (population n),Real.mul_rpow hn.le
    (mul_pos (hδ n) (high_evidence_pos M)).le]
  field_simp

end ParticleReview.Shrinking.TimeClosure
