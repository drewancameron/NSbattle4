module

public import ParticleGrowingDrivingDefs
public import RefreshNoiseEquation
import all RefreshNoiseEquation
import all BackwardNoiseEquation

/-! # Backward equation on the logarithmic batch grid

G2T.49 and G2T.51 use the actual initialization and all the innovations
of batch j+1, each tested from its completion time. The forward identity
is pathwise, even for a terminal time strictly inside a cell. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem innovation_backward_eq (k : Width n) (j : ℕ)
    (ω : Noise M k) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let E (g : Point d → ℝ) := batchInnovation S k j g ω
    let g v := refreshBackward M S.moves s v (refreshBackwardGenerator M S.moves v f)
    IntervalIntegrable (fun v => E (g v)) volume s t ∧
    E (refreshBackward M S.moves s t f) = E f + ∫ v in s..t, E (g v) := by
  intro E g
  let P := childLaw S k (live S k ω j) (ω.2 j).1
  let F (i : Slot k) (v : ℝ) := innovation S k j i (g v) ω
  have he (i : Slot k) : IntervalIntegrable (F i) volume s t ∧
      innovation S k j i (refreshBackward M S.moves s t f) ω =
        innovation S k j i f ω + ∫ v in s..t, F i v := by
    apply S.backward_measure_pair (Measure.dirac (birth S k ω (j+1) i))
      P (fun h => innovation S k j i h ω) _ hs hst hf hb
    intro h _ _ _
    rw [integral_dirac]
    rfl
  have hsum : (fun v => E (g v)) = fun v => ∑ i, F i v := rfl
  rw [hsum]
  constructor
  · rw [show (fun v => ∑ i, F i v) = ∑ i, F i by ext v; simp]
    exact IntervalIntegrable.sum _ (fun i _ => (he i).1)
  · rw [intervalIntegral.integral_finsetSum (fun i _ => (he i).1)]
    unfold E batchInnovation
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (he i).2

theorem backwardNoise_eq_initial_add_completed_add_integral (k : Width n)
    (ω : Noise M k) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    IntervalIntegrable (fun v => backwardNoise S v (refreshBackwardGenerator M S.moves v f) k ω) volume 0 t ∧
    backwardNoise S t f k ω = Real.sqrt (population n) *
      (((∑ i, f (ω.1 i)) / population n) - ∫ x, f x ∂M.prior) +
      (∑ j ∈ Finset.range (completed k t), batchInnovation S k j f ω) / Real.sqrt (population n) +
      ∫ v in 0..t, backwardNoise S v (refreshBackwardGenerator M S.moves v f) k ω := by
  let N := population n
  let J := Finset.range (completed k t)
  let a (j : ℕ) := time k (j+1)
  let A (v : ℝ) := refreshBackwardGenerator M S.moves v f
  let I (g : Point d → ℝ) := ((∑ i, g (ω.1 i)) / N) - ∫ x, g x ∂M.prior
  let init (v : ℝ) := I (refreshBackward M S.moves 0 v (A v))
  let F (j : ℕ) (v : ℝ) := batchInnovation S k j (refreshBackward M S.moves (a j) v (A v)) ω
  let P (j : ℕ) (v : ℝ) := if a j ≤ v then F j v else 0
  have hclock (j : ℕ) (v : ℝ) : a j ≤ v ↔ j < completed k v := by
    rw [show j < completed k v ↔ j+1 ≤ ⌊v / step k⌋₊ from Iff.rfl,
      Nat.le_floor_iff' (Nat.succ_ne_zero _), le_div_iff₀ (step_pos k)]
    rfl
  have ha (j) : 0 ≤ a j := time_nonneg k _
  -- The initialization lemma only reads the first component of its input.
  let ξ := Classical.arbitrary (NestedSampling.Noise M.toSamplerData n)
  have hinit : IntervalIntegrable init volume 0 t ∧
      I (refreshBackward M S.moves 0 t f) = I f + ∫ v in 0..t, init v :=
    S.initial_backward_eq n (ω.1,ξ.2) ht hf hb
  have hP (j) (hj : j ∈ J) : IntervalIntegrable (P j) volume 0 t ∧
      batchInnovation S k j (refreshBackward M S.moves (a j) t f) ω =
        batchInnovation S k j f ω + ∫ v in 0..t, P j v := by
    have h := (hclock j t).mpr (Finset.mem_range.mp hj)
    obtain ⟨hi,he⟩ := innovation_backward_eq S k j ω (ha j) h hf hb
    obtain ⟨hi',he'⟩ := integrate_from_event (ha j) h hi
    exact ⟨hi',he.trans (congrArg (_ + ·) he'.symm)⟩
  have heq (v : ℝ) (hv : v ∈ Icc 0 t) : backwardNoise S v (A v) k ω =
      Real.sqrt N * init v + (∑ j ∈ J, P j v) / Real.sqrt N := by
    have hsub : Finset.range (completed k v) ⊆ J :=
      Finset.range_mono (completed_mono k hv.2)
    have hsum : (∑ j ∈ Finset.range (completed k v), F j v) = ∑ j ∈ J, P j v := by
      calc
        _ = ∑ j ∈ Finset.range (completed k v), P j v := by
          apply Finset.sum_congr rfl
          exact fun j hj => (ite_eq_left ((hclock j v).mpr (Finset.mem_range.mp hj))).symm
        _ = _ := Finset.sum_subset hsub (fun j _ hj =>
          ite_eq_right (fun h => hj (Finset.mem_range.mpr ((hclock j v).mp h))))
    rw [backwardNoise, generalDrivingNoise, centeredRecord_zero]
    exact congrArg (fun y => Real.sqrt N * init v + y / Real.sqrt N) hsum
  have hsum : IntervalIntegrable (fun v => ∑ j ∈ J, P j v) volume 0 t := by
    rw [show (fun v => ∑ j ∈ J, P j v) = ∑ j ∈ J, P j by ext v; simp]
    exact IntervalIntegrable.sum J (fun j hj => (hP j hj).1)
  have hi : IntervalIntegrable (fun v => Real.sqrt N * init v) volume 0 t :=
    hinit.1.const_mul _
  have hb' : IntervalIntegrable (fun v => (∑ j ∈ J, P j v) / Real.sqrt N) volume 0 t := by
    simpa only [div_eq_mul_inv] using hsum.mul_const (Real.sqrt N)⁻¹
  have eq' := fun v (hv : v ∈ Ioo 0 t) => heq v ⟨hv.1.le,hv.2.le⟩
  refine ⟨(hi.add hb').congr_uIoo (uIoo_of_le ht ▸ fun v hv => (eq' v hv).symm), ?_⟩
  have hsumEq : (∑ j ∈ J, batchInnovation S k j (refreshBackward M S.moves (a j) t f) ω) =
      (∑ j ∈ J, batchInnovation S k j f ω) + ∑ j ∈ J, ∫ v in 0..t, P j v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j hj => (hP j hj).2)
  rw [intervalIntegral.integral_congr_Ioo_of_le ht eq', intervalIntegral.integral_add hi hb',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun j hj => (hP j hj).1)]
  rw [backwardNoise, generalDrivingNoise, centeredRecord_zero]
  change Real.sqrt N * I (refreshBackward M S.moves 0 t f) +
      (∑ j ∈ J, batchInnovation S k j (refreshBackward M S.moves (a j) t f) ω) / Real.sqrt N =
    Real.sqrt N * I f + (∑ j ∈ J, batchInnovation S k j f ω) / Real.sqrt N +
      (Real.sqrt N * (∫ v in 0..t, init v) + _ / Real.sqrt N)
  rw [hinit.2, hsumEq]
  ring

end ParticleReview.Growing
