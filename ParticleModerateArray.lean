module

public import ParticleModerateTilt
public import ParticleModerateReplace

/-! # A triangular array on the actual sampler

Initialization and the first k birth innovations share a row. The
test for a birth can depend on its deterministic index and row size.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Moderate

variable {d : ℕ} (D : SamplerData d) (n : ℕ)
    (g : Point d → ℝ) (F : ℕ → Point d → ℝ) (k : ℕ)

def rowSource (ω : Noise D n) :=
  ((∑ i : Label n, priorZ D g (ω.1 i)) +
    ∑ j ∈ Finset.range k, birthInnovation D n j (F j) ω) / sqrt (population n)

def rowBracket (ω : Noise D n) :=
  priorCov D g +
    (∑ j ∈ Finset.range k, birthPredictableCov D n j (F j) (F j) ω) / population n

theorem tilt_eq (θ z : ℝ) (ω : Noise D n) :
    tilt D n g F (θ*(z / sqrt (population n))) k ω =
    exp (θ*z*rowSource D n g F k ω - θ^2/2*z^2*rowBracket D n g F k ω) := by
  have hN : 0 < population n := by unfold population; positivity
  have hs := Real.sqrt_pos.mpr hN
  unfold tilt startTilt rowSource rowBracket
  rw [← exp_add]
  congr 1
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Label, Nat.cast_add,Nat.cast_ofNat]
  rw [show (n:ℝ) + 2 = population n from rfl, mul_pow θ,div_pow,Real.sq_sqrt hN.le]
  field_simp
  ring

variable {D n g F k}

theorem row_control (D : SamplerData d) (n : ℕ) {C B t : ℝ}
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ C) (hb : 2*C ≤ B)
    (hv : |priorCov D g| ≤ B) (hc : C*C+C*C ≤ B)
    (hk : (k:ℝ) ≤ population n*t)
    (hf : ∀ j < k, Measurable (F j)) (bf : ∀ j < k, ∀ x, |F j x| ≤ C) :
    Measurable (rowSource D n g F k) ∧
    (∀ ω, |rowSource D n g F k ω| ≤ sqrt (population n)*((1+t)*B)) ∧
    (∀ ω, |rowBracket D n g F k ω| ≤ (1+t)*B) := by
  have hN : 0 < population n := by unfold population; positivity
  have hs := Real.sqrt_pos.mpr hN
  have hB := (abs_nonneg _).trans hv
  have sum (u : ℕ → ℝ) (bu : ∀ j < k, |u j| ≤ B) :
      |∑ j ∈ Finset.range k, u j| ≤ population n*t*B := by
    refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hk hB))
    simpa using Finset.sum_le_sum (s := Finset.range k) fun j hj => bu j (Finset.mem_range.mp hj)
  refine ⟨?_,?_,?_⟩
  · apply Measurable.div_const
    apply Measurable.add
    · exact Finset.measurable_fun_sum _ fun i _ =>
        (hg.comp ((measurable_pi_apply i).comp measurable_fst)).sub measurable_const
    · exact Finset.measurable_fun_sum _ fun j hj => (measurable_birthInnovation_completed D n j
        _ (hf j (Finset.mem_range.mp hj)) ⟨_,bf j (Finset.mem_range.mp hj)⟩).mono
          ((completedFiltration D n).le _) le_rfl
  · intro ω
    unfold rowSource
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
    have hi : |∑ i : Label n, priorZ D g (ω.1 i)| ≤ population n*B := by
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      simpa [Label,population] using Finset.sum_le_sum (s := Finset.univ) fun i =>
        fun _ => (priorZ_le D bg (ω.1 i)).trans hb
    refine (abs_add_le ..).trans ((add_le_add hi (sum _ fun j hj =>
      (abs_birthInnovation_le D n j _ (bf j hj) ω).trans hb)).trans_eq ?_)
    rw [mul_right_comm (sqrt _),← sq,Real.sq_sqrt hN.le]
    ring
  · intro ω
    refine (abs_add_le ..).trans ?_
    rw [abs_div,abs_of_pos hN]
    apply (add_le_add hv (div_le_div_of_nonneg_right (sum _ fun j hj =>
      (abs_cov_borel_le D n j ω _ _ (bf j hj) (bf j hj)).trans hc) hN.le)).trans_eq
    field_simp

end ParticleReview.Moderate
