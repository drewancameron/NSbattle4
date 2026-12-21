module

public import ParticleReports

/-! # Combining comparisons on the changing row spaces -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d}
  {X Y : (n : ℕ) → Noise M.toSamplerData n → ℝ}

theorem RowL2.add (hX : RowL2 M X) (hY : RowL2 M Y) :
    RowL2 M (fun n ω => X n ω + Y n ω) := by
  refine ⟨fun n => (hX.1 n).add (hY.1 n), ?_⟩
  exact squeeze_zero (fun _ => lpNorm_nonneg)
    (fun n => lpNorm_add_le (g := Y n) (hX.1 n) (by norm_num))
    (by simpa using hX.2.add hY.2)

theorem RowL2.sub (hX : RowL2 M X) (hY : RowL2 M Y) :
    RowL2 M (fun n ω => X n ω - Y n ω) := by
  refine ⟨fun n => (hX.1 n).sub (hY.1 n), ?_⟩
  exact squeeze_zero (fun _ => lpNorm_nonneg)
    (fun n => lpNorm_sub_le (g := Y n) (hX.1 n) (by norm_num))
    (by simpa using hX.2.add hY.2)

theorem RowL2.const_mul (hX : RowL2 M X) (c : ℝ) :
    RowL2 M (fun n ω => c * X n ω) := by
  refine ⟨fun n => (hX.1 n).const_mul _, ?_⟩
  change Tendsto (fun n => lpNorm (c • X n) 2 (runLaw M.toSamplerData n)) _ _
  simp_rw [lpNorm_const_smul]
  simpa using hX.2.const_mul ‖c‖

theorem RowL2.congr (hX : RowL2 M X) (he : ∀ n ω, X n ω = Y n ω) : RowL2 M Y :=
  (show X = Y from funext fun n => funext (he n)) ▸ hX

def RegularCurve (H : ℝ) (U : ℝ → Point d → ℝ) : Prop :=
  (∀ s ∈ Icc 0 H, Measurable (U s)) ∧
  (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U s x| ≤ B) ∧ UniformTimeTest H U

end ParticleReview
