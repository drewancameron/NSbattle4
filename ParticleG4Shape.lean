module

public import ParticleG4Profile
import all ParticleG4DifferentLimit
import MovingCutTimeModulus
import RefreshCovarianceRegularity

/-! # G4. Shape of the limiting split profile

The finite-row order passes to the integrated split intensity. This avoids
any choice of a pointwise version of the intensity at exceptional times.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {t C D : ℝ} {f g : Point d → ℝ}

theorem splitIntegral_antitone (hrev : S.Reversible)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
    (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x) :
    AntitoneOn (fun l => splitIntegral S l t f g) (Icc 0 t) := by
  intro l hl u hu hlu
  have h (a : ℝ) (ha : a ∈ Icc 0 t) :=
    expectation (X := fun n ω => splitPairs S n ω a t f g)
      (splitPairs_fixed S hrev ha.1 ha.2 hf hg bf bg)
  apply le_of_tendsto_of_tendsto' (h u hu).2 (h l hl).2
  intro n
  exact integral_mono (((h u hu).1 n).integrable (by norm_num))
    (((h l hl).1 n).integrable (by norm_num)) (fun ω => splitPairs_antitone S n ω t pf pg hl hu hlu)

/-- The normalized limit is a continuous survival function on [0,t]. -/
theorem splitProfileLimit_survival (hrev : S.Reversible) (ht : 0 < t) :
    let P := fun l => splitProfileLimit S l t
    ContinuousOn P (Icc 0 t) ∧ AntitoneOn P (Icc 0 t) ∧
      P 0 = 1 ∧ P t = 0 ∧ MapsTo P (Icc 0 t) (Icc 0 1) := by
  intro P
  let u : Point d → ℝ := fun _ => 1
  have hu : Measurable u := measurable_const
  have bu : ∀ x, |u x| ≤ 1 := fun _ => abs_one.le
  obtain ⟨hm,hb⟩ := movingCut_test_bound M hu bu (r t)
  have hD : 0 < cutVariance S t + t := add_pos_of_nonneg_of_pos
    (refreshXiCov_self_nonneg M S.moves S.markov_moves ht.le hm ⟨_,hb⟩) ht
  have hmono : AntitoneOn P (Icc 0 t) := fun _ hl _ hv h =>
    div_le_div_of_nonneg_right (splitIntegral_antitone S hrev hu hu bu bu (fun _ => zero_le_one)
      (fun _ => zero_le_one) hl hv h) hD.le
  have h0 : P 0 = 1 := by
    unfold P splitProfileLimit
    rw [splitIntegral_unit_zero S hrev ht.le,div_self hD.ne']
  have h1 : P t = 0 := by simp [P,splitProfileLimit]
  refine ⟨(continuousOn_splitIntegral S hrev ht.le hu hu bu bu).div_const _,hmono,h0,h1,?_⟩
  intro l hl
  exact ⟨h1.symm.le.trans (hmono hl ⟨ht.le,le_rfl⟩ hl.2),
    (hmono ⟨le_rfl,ht.le⟩ hl hl.1).trans h0.le⟩

end ParticleReview
