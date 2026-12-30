module

public import ParticleLocationTicket
public import ParticleLocationKernel

/-! # The shared draw on physical and auxiliary states

A tagged draw of a move is encoded as the new physical state. A hold
retains the entire old state on both spaces. The two decodings commute
pointwise, including on exceptional rank fibres. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location

variable {d : ℕ} {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
    {M : Model d} {e : Point d → E}

def read (e : Point d → E) (x : E) (w : ℝ × Point d) : E :=
  if w.1 = 1 then e w.2 else x

theorem measurable_read (he : Measurable e) {X : Type*} [MeasurableSpace X]
    {x : X → E} {w : X → ℝ × Point d} (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun u => read e (x u) (w u)) :=
  Measurable.ite (measurableSet_eq_fun hw.fst measurable_const) (he.comp hw.snd) hx

omit [MeasurableSpace E] in
theorem read_commute (e : Point d → E) (x : Point d) (w : ℝ × Point d) :
    read e (e x) w = e (read id x w) := by
  by_cases h : w.1 = 1 <;> simp [read,h]

namespace Family
variable (F : Family E π) (he : Measurable e) (hp : M.prior.map e = π)

omit [IsProbabilityMeasure π] in
private theorem read_apply {X : Type*} [MeasurableSpace X] (f : Point d → X)
    (hf : Measurable f) (x : X) (e : Point d → E) (M : Model d)
    (p : Gate.Shape) (a : E) {V : Set X} (hV : MeasurableSet V) :
    (F.ticket M e p a).map (read f x) V =
      (∫⁻ y in f ⁻¹' V, ENNReal.ofReal (F.w p a (e y)) ∂M.prior) +
        V.indicator (fun _ => ENNReal.ofReal (1 - ∫ b, F.w p a b ∂π)) x := by
  have h : Measurable (read f x) := measurable_read hf measurable_const measurable_id
  rw [Measure.map_apply h hV,ticket,Measure.add_apply,
    Measure.map_apply measurable_prodMk_left (h hV),Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply' _ (h hV)]
  have ha : Prod.mk (1:ℝ) ⁻¹' (read f x ⁻¹' V) = f ⁻¹' V := by
    ext y
    simp [read]
  rw [ha,withDensity_apply _ (hf hV)]
  by_cases hmem : x ∈ V <;> simp [Set.indicator,read,hmem]

include he hp in
theorem ticket_target (p : Gate.Shape) (a : E) :
    (F.ticket M e p a).map (read e a) = F.kernel p a := by
  ext V hV
  rw [F.read_apply e he a e M p a hV,F.pull_lintegral e he hp p a hV,F.kernel_apply_set p a hV]
  by_cases h : a ∈ V <;> simp [h]

omit [IsProbabilityMeasure π] in
theorem ticket_smooth (p : Gate.Shape) (x : Point d) :
    (F.ticket M e p (e x)).map (read id x) = (F.pull e he hp).kernel p x := by
  ext V hV
  rw [F.read_apply id measurable_id x e M p (e x) hV,kernel_apply_set _ p x hV]
  by_cases h : x ∈ V <;> simp only [preimage_id,pull_w,Set.indicator,h,ite_true,ite_false]
  rw [F.pull_integral e he hp]

/-- Projection holds on the whole smooth space before the strict rank test. -/
theorem kernel_map (p : Gate.Shape) (x : Point d) :
    ((F.pull e he hp).kernel p x).map e = F.kernel p (e x) := by
  rw [← F.ticket_smooth he hp p x,Measure.map_map he
    (show Measurable (read id x) from measurable_read measurable_id measurable_const measurable_id)]
  rw [show e ∘ read id x = read e (e x) from funext fun w => (read_commute e x w).symm]
  exact F.ticket_target he hp p (e x)

end Family
end ParticleReview.Location
