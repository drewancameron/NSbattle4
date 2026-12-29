module

public import ParticleGrowingBase

/-! # Simultaneous substitution at a vector of distinct labels -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {k : Width n}

def substitute (X : Label n → Point d) (v : Slot k → Label n) (Y : Slot k → Point d)
    (i : Label n) : Point d := by
  classical
  exact if h : ∃ a, v a = i then Y h.choose else X i

theorem substitute_at (X : Label n → Point d) (v : Slot k → Label n)
    (Y : Slot k → Point d) (hv : Function.Injective v) (a : Slot k) :
    substitute X v Y (v a) = Y a := by
  have h : ∃ b, v b = v a := ⟨a,rfl⟩
  rw [substitute, dite_eq_left h, hv h.choose_spec]

theorem substitute_off (X : Label n → Point d) (v : Slot k → Label n)
    (Y : Slot k → Point d) (i : Label n) (hi : ∀ a, i ≠ v a) :
    substitute X v Y i = X i := by
  rw [substitute, dite_eq_right (fun ⟨a,h⟩ => hi a h.symm)]

theorem measurable_substitute {A : Type*} [MeasurableSpace A]
    {X : A → Label n → Point d} {v : A → Slot k → Label n} {Y : A → Slot k → Point d}
    (hx : Measurable X) (hv : Measurable v) (hy : Measurable Y) :
    Measurable (fun a => substitute (X a) (v a) (Y a)) := by
  let g (p : ((Label n → Point d) × (Slot k → Point d)) × (Slot k → Label n)) :=
    substitute p.1.1 p.2 p.1.2
  have hg : Measurable g := by
    apply measurable_from_prod_countable_left
    intro w
    apply Measurable.of_eval
    intro i
    unfold g substitute
    by_cases h : ∃ a, w a = i
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply h.choose).comp measurable_snd
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply i).comp measurable_fst
  exact hg.comp ((hx.prodMk hy).prodMk hv)

end ParticleReview.Growing
