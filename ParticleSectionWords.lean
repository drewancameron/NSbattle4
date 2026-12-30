module

public import ParticleSectionGrid
public import ParticleSectionNoise

/-! # Iterated section tests on the deterministic grid

The terminal mark is either the given test or the constant one for
counting strict records. Each new letter applies one masked section step.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    (π : Measure X) (μ : Measure Ω)
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {n d : ℕ}

abbrev SectionWord (n d : ℕ) := Bool × (Fin d → SectionCell n)

def wordStep (z f : X → ℝ) {n : ℕ} : {d : ℕ} → SectionWord n d → X → ℝ
  | 0, w => if w.1 then f else 1
  | d+1, w => maskedStep D Q z (leftEdge (w.2 0))
      (wordStep z f (n := n) (d := d) (w.1, Fin.tail w.2))

omit [IsMarkovKernel D] [IsMarkovKernel Q] in
theorem wordStep_cons (z f : X → ℝ) (i : SectionCell n) (w : SectionWord n d) :
    wordStep D Q z f (n := n) (d := d+1) (w.1, Fin.cons i w.2) =
      maskedStep D Q z (leftEdge i) (wordStep D Q z f w) := by
  simp [wordStep]

theorem wordStep_unit (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (w : SectionWord n d) :
    Measurable (wordStep D Q z f w) ∧ ∀ x, |wordStep D Q z f w x| ≤ 1 := by
  induction d with
  | zero =>
    rw [wordStep]
    split
    · exact ⟨hf,hb⟩
    · exact ⟨measurable_one, by simp⟩
  | succ d ih =>
    obtain ⟨hm,ht⟩ := ih (w.1, Fin.tail w.2)
    rw [wordStep]
    exact ⟨measurable_maskedStep D Q hz _ hm, abs_maskedStep D Q hz _ ht⟩

def Quiet (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ) (n k : ℕ) (R : ℝ)
    (ζ : DirectNoise X Ω n) : Prop :=
  ∀ j d : ℕ, j ≤ k → d ≤ k+1 → ∀ w : SectionWord n d,
    |source π μ z F (wordStep D Q z f w) j ζ| ≤ (d+1 : ℝ) * R

end ParticleReview.Growing
