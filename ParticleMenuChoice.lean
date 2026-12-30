module

public import ParticleMenuNative
public import ParticleMenuFamily
public import ParticleMenuLocal

/-! # From predictable menu choices to operator tracking

The choice at event k+1 uses the clock k/N. Almost every time suffices for
comparison to a deterministic choice. The clock selector itself needs a
grid stability check because a Borel decision can disagree on every grid.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory NestedSampling
open scoped Topology
namespace ParticleReview.Menu
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E] {ι : Type}
  {π : Measure E} {z : E → ℝ} {K : ι → Fin M.T → Kernel E E}

def GridStable (i : ℝ → ι) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∀ᶠ n in atTop, i ((completed n s : ℝ) / population n) = i s

variable [MeasurableSpace ι]

def clock (E : Type*) [MeasurableSpace E] (i : ℝ → ι) : Selector E ι where
  c n k _ _ := i ((k : ℝ) / population n)
  measurable _ _ := measurable_const

namespace Lift
variable [Fintype ι] [MeasurableSingletonClass ι] (D : Lift M π z K)

def oracle (i : ℝ → ι) (hi : Measurable i) : MenuOracle M where
  schedule s := D.schedule (i s)
  measurable_draw j := by
    let Ω := ℝ × Point d × Point d × ℝ
    exact (measurable_from_prod_countable_left
      (f := fun p : Ω × ι => (D.schedule p.2).draw j p.1.2.1 p.1.2.2)
      (fun a => ((D.schedule a).measurable_draw j).comp measurable_snd)).comp
      (measurable_id.prodMk (hi.comp measurable_fst))

def Agrees (C : Selector E ι) (i : ℝ → ι) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun n => runLaw M.toSamplerData n
    {ω | C.c n (completed n s) (D.encode ∘ (D.rule C).live n ω (completed n s))
      (ω.2 (completed n s)).1 ≠ i s}) atTop (𝓝 0)

theorem clock_agrees {i : ℝ → ι} (hg : GridStable i) : D.Agrees (clock E i) i := by
  filter_upwards [hg] with s hs
  apply tendsto_const_nhds.congr'
  filter_upwards [hs] with n hn
  simp [clock, hn]

variable [Nonempty ι]

theorem rule_inputs (C : Selector E ι) (H : ℝ) :
    ∃ _ : (D.rule C).Envelope H, (D.rule C).Selects (family D.schedule D.reversible) H :=
  Menu.inputs D.schedule D.reversible (D.rule C) (fun _ _ _ _ => ⟨_,rfl⟩) H

variable {D} {C : Selector E ι} {i : ℝ → ι}

theorem Agrees.tracks (h : D.Agrees C i) (hi : Measurable i) (H : ℝ) :
    (D.rule C).Tracks (family D.schedule D.reversible) (D.oracle i hi) H := by
  have ha := ae_mono (Measure.restrict_mono ((show Ioo (0 : ℝ) H ⊆ Ioi 0 from fun _ hx => hx.1)) (le_refl (volume : Measure ℝ))) h
  filter_upwards [ha] with s hs
  refine ⟨i s,rfl,fun ε hε => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hbad he
  apply hbad
  refine ⟨i s,?_,(family D.schedule D.reversible).close_refl _ hε⟩
  exact congrArg D.schedule he

end Lift
end ParticleReview.Menu
