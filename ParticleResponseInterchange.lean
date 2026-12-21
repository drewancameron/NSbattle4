module

public import ParticleResponseTime
import all BackwardNoiseEquation

/-! # Integrating the scheduled backward noise

Each innovation at event j enters at time j/N. Integrating its terminal
test from this time to the reporting horizon recovers the response of the
exact completed total. This calculation is pathwise and uses the actual
survivor kernel conditional on the deletion order. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {g : Point d → ℝ} {C s t : ℝ}

/-- The response identity tested against an arbitrary finite measure. -/
theorem integral_totalCurve (μ : Measure (Point d)) [IsFiniteMeasure μ]
    (hs : 0 ≤ s) (hst : s ≤ t) (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    IntegrableOn (fun v => ∫ x, totalIntegrand S g s v x ∂μ) (Ioo s t) ∧
    (∫ x, totalCurve S t g s x ∂μ) =
      (∫ x, r s * g x ∂μ) + ∫ v in Ioo s t, ∫ x, totalIntegrand S g s v x ∂μ := by
  have hi : Integrable (Function.uncurry (totalIntegrand S g s))
      ((volume.restrict (Ioo s t)).prod μ) := by
    apply Integrable.of_bound (measurable_totalIntegrand S hg hs).aestronglyMeasurable
      (2*C*Real.exp (2*t))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with p hp
    exact abs_totalIntegrand_le S hb hs (Ioo_subset_Icc_self hp) p.2
  refine ⟨hi.integral_prod_left, ?_⟩
  have hgi : Integrable g μ := .of_bound hg.aestronglyMeasurable C (ae_of_all μ hb)
  have hi' : Integrable (fun y => ∫ v in Ioo s t, totalIntegrand S g s v y) μ := hi.integral_prod_right
  rw [integral_integral_swap hi, ← integral_add (hgi.const_mul (r s)) hi']
  exact integral_congr_ae (ae_of_all μ (totalCurve_eq S hst g))

private theorem response_measure_pair (μ ν : Measure (Point d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (E : (Point d → ℝ) → ℝ)
    (hE : ∀ {f : Point d → ℝ}, Measurable f → ∀ {B : ℝ}, (∀ x, |f x| ≤ B) →
      E f = (∫ x, f x ∂μ) - ∫ x, f x ∂ν)
    (hs : 0 ≤ s) (hst : s ≤ t) (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    let A v := refreshBackward M S.moves s v (totalForcing S g v)
    IntervalIntegrable (fun v => r v * E (A v)) volume s t ∧
    E (totalCurve S t g s) = E (fun x => r s * g x) + ∫ v in s..t, r v * E (A v) := by
  intro A
  obtain ⟨hμ,eμ⟩ := integral_totalCurve S μ hs hst hg hb
  obtain ⟨hν,eν⟩ := integral_totalCurve S ν hs hst hg hb
  have he : EqOn (fun v => r v * E (A v))
      (fun v => (∫ x, totalIntegrand S g s v x ∂μ) - ∫ x, totalIntegrand S g s v x ∂ν)
      (Ioo s t) := by
    intro v hv
    have hA : Measurable (A v) := (refreshBackwardRegular_of_model M S.moves S.markov_moves
      t _ (measurable_totalForcing_at S hg v) ⟨_, abs_totalForcing_le S hb v⟩ s v hs
      hv.1.le hv.2.le).1
    have bA := S.abs_backward_le_exp hs hv.1.le (abs_totalForcing_le S hb v)
    dsimp only [totalIntegrand]
    rw [hE hA bA, integral_const_mul, integral_const_mul, mul_sub]
  have br (x) : |r s * g x| ≤ |r s| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
    ((hμ.sub hν).congr_fun he.symm measurableSet_Ioo), ?_⟩
  rw [hE (measurable_totalCurve S hg hs hst) (abs_totalCurve_le S hb hs hst),
    hE (hg.const_mul _) br, eμ, eν, intervalIntegral.integral_of_le hst,
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo he,
    integral_sub hμ hν]
  ring

private theorem initial_totalCurve (n : ℕ) (ω : Noise M.toSamplerData n)
    (ht : 0 ≤ t) (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    let E (f : Point d → ℝ) := liveMean M.toSamplerData n ω 0 f - ∫ x, f x ∂M.prior
    let A v := refreshBackward M S.moves 0 v (totalForcing S g v)
    IntervalIntegrable (fun v => r v * E (A v)) volume 0 t ∧
    E (totalCurve S t g 0) = E g + ∫ v in 0..t, r v * E (A v) := by
  intro E A
  have he : (fun x => r 0 * g x) = g := by funext x; simp [r]
  suffices IntervalIntegrable (fun v => r v * E (A v)) volume 0 t ∧
      E (totalCurve S t g 0) = E (fun x => r 0 * g x) + ∫ v in 0..t, r v * E (A v) by
    rw [he] at this
    exact this
  apply response_measure_pair S (recordMeasureAt M n ω 0) M.prior E _ le_rfl ht hg hb
  intro f hf B b
  rw [integral_recordMeasureAt_bounded M n ω le_rfl hf b]
  simp [E, recordAt, recordMean, completed]

private theorem innovation_totalCurve (n j : ℕ) (ω : Noise M.toSamplerData n)
    (hs : 0 ≤ s) (hst : s ≤ t) (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    let E (f : Point d → ℝ) := S.birthInnovation n j f ω
    let A v := refreshBackward M S.moves s v (totalForcing S g v)
    IntervalIntegrable (fun v => r v * E (A v)) volume s t ∧
    E (totalCurve S t g s) = E (fun x => r s * g x) + ∫ v in s..t, r v * E (A v) := by
  intro E A
  apply response_measure_pair S (Measure.dirac (S.birth n ω (j+1)))
    (S.survivorKernel n (S.live n ω j,(ω.2 j).1)) E _ hs hst hg hb
  intro f hf B b
  rw [integral_dirac, S.integral_survivorKernel n _ _ _ hf b]
  rfl

/-- Exact T1 driving decomposition on every row. The weight of the newborn
uses the right endpoint (j+1)/N, the first time at which it is completed. -/
theorem totalCurve_interchange (ht : 0 ≤ t) (hg : Measurable g) (hb : ∀ x, |g x| ≤ C)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    S.generalDrivingNoise t (totalCurve S t g 0) (totalCurve S t g) n ω =
      S.generalDrivingNoise t g (fun s x => r s * g x) n ω +
        ∫ v in Ioo 0 t, r v * S.backwardNoise v (totalForcing S g v) n ω := by
  let N := population n
  have hN : 0 < N := by dsimp [N, population]; positivity
  let J := Finset.range (completed n t)
  let a (j : ℕ) := ((j+1:ℕ) : ℝ) / N
  let A (v : ℝ) := totalForcing S g v
  let I (f : Point d → ℝ) := liveMean M.toSamplerData n ω 0 f - ∫ x, f x ∂M.prior
  let init (v : ℝ) := r v * I (refreshBackward M S.moves 0 v (A v))
  let F (j : ℕ) (v : ℝ) := S.birthInnovation n j (refreshBackward M S.moves (a j) v (A v)) ω
  let P (j : ℕ) (v : ℝ) := if a j ≤ v then r v * F j v else 0
  have hclock (j : ℕ) (v : ℝ) : a j ≤ v ↔ j < completed n v := by
    rw [show j < completed n v ↔ j+1 ≤ ⌊N*v⌋₊ from Iff.rfl,
      Nat.le_floor_iff' (Nat.succ_ne_zero _), mul_comm N v]
    exact div_le_iff₀ hN
  have ha (j) : 0 ≤ a j := div_nonneg (Nat.cast_nonneg _) hN.le
  have hinit : IntervalIntegrable init volume 0 t ∧
      I (totalCurve S t g 0) = I g + ∫ v in 0..t, init v :=
    initial_totalCurve S n ω ht hg hb
  have hP (j) (hj : j ∈ J) : IntervalIntegrable (P j) volume 0 t ∧
      S.birthInnovation n j (totalCurve S t g (a j)) ω =
        S.birthInnovation n j (fun x => r (a j) * g x) ω + ∫ v in 0..t, P j v := by
    have h := (hclock j t).mpr (Finset.mem_range.mp hj)
    obtain ⟨hi,he⟩ := innovation_totalCurve S n j ω (ha j) h hg hb
    obtain ⟨hi',he'⟩ := integrate_from_event (ha j) h hi
    exact ⟨hi',he.trans (congrArg (_ + ·) he'.symm)⟩
  have heq (v : ℝ) (hv : v ∈ Ioo 0 t) : r v * S.backwardNoise v (A v) n ω =
      Real.sqrt N * init v + (∑ j ∈ J, P j v) / Real.sqrt N := by
    have hsub : Finset.range (completed n v) ⊆ J :=
      Finset.range_mono (Nat.floor_mono (mul_le_mul_of_nonneg_left hv.2.le hN.le))
    have hsum : r v * (∑ j ∈ Finset.range (completed n v), F j v) = ∑ j ∈ J, P j v := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ j ∈ Finset.range (completed n v), P j v := by
          apply Finset.sum_congr rfl
          exact fun j hj => (ite_eq_left ((hclock j v).mpr (Finset.mem_range.mp hj))).symm
        _ = _ := Finset.sum_subset hsub (fun j _ hj =>
          ite_eq_right (fun h => hj (Finset.mem_range.mpr ((hclock j v).mp h))))
    rw [← hsum]
    change r v * (Real.sqrt N * I (refreshBackward M S.moves 0 v (A v)) +
      (∑ j ∈ Finset.range (completed n v), F j v) / Real.sqrt N) = _
    unfold init
    ring
  have hsum : IntervalIntegrable (fun v => ∑ j ∈ J, P j v) volume 0 t := by
    rw [show (fun v => ∑ j ∈ J, P j v) = ∑ j ∈ J, P j by ext v; simp]
    exact IntervalIntegrable.sum J (fun j hj => (hP j hj).1)
  have hi : IntervalIntegrable (fun v => Real.sqrt N * init v) volume 0 t :=
    hinit.1.const_mul _
  have hi' : IntervalIntegrable (fun v => (∑ j ∈ J, P j v) / Real.sqrt N) volume 0 t := by
    simpa only [div_eq_mul_inv] using hsum.mul_const (Real.sqrt N)⁻¹
  have hsumEq : (∑ j ∈ J, S.birthInnovation n j (totalCurve S t g (a j)) ω) =
      (∑ j ∈ J, S.birthInnovation n j (fun x => r (a j) * g x) ω) +
        ∑ j ∈ J, ∫ v in 0..t, P j v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j hj => (hP j hj).2)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_congr_Ioo_of_le ht heq, intervalIntegral.integral_add hi hi',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun j hj => (hP j hj).1)]
  change Real.sqrt N * I (totalCurve S t g 0) +
      (∑ j ∈ J, S.birthInnovation n j (totalCurve S t g (a j)) ω) / Real.sqrt N =
    Real.sqrt N * I g +
      (∑ j ∈ J, S.birthInnovation n j (fun x => r (a j) * g x) ω) / Real.sqrt N +
      (Real.sqrt N * (∫ v in 0..t, init v) + _ / Real.sqrt N)
  rw [hinit.2, hsumEq]
  ring

/-- At horizon zero no correction is present on the entire common time interval. -/
theorem totalCurve_zero (hs : 0 ≤ s) (g : Point d → ℝ) : totalCurve S 0 g s = g := by
  funext x
  rw [totalCurve_const S hs]
  simp [r]

private theorem product_constant (a c : ℝ)
    (Rs : List (ProbabilityTheory.Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, ProbabilityTheory.IsMarkovKernel R) :
    refreshProduct M Rs a (fun _ => c) = fun _ => c := by
  induction Rs with
  | nil => rfl
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    change refreshStep M R a (refreshProduct M Rs a (fun _ => c)) = _
    rw [ih hRs]
    funext x
    simp [refreshStep]

theorem totalForcing_constant (c v : ℝ) : totalForcing S (fun _ => c) v = fun _ => 0 := by
  funext x
  simp [totalForcing, cutTest, product_constant (M := M) (r v) c S.moves S.markov_moves]

/-- The unit payoff has no forcing. Its backward test is spatially constant. -/
theorem totalCurve_constant (ht : 0 ≤ t) (hs : 0 ≤ s) (c : ℝ) :
    totalCurve S t (fun _ => c) s = fun _ => r (min s t) * c := by
  funext x
  let u := min s t
  have hu := le_min hs ht
  have he : (∫ v in Ioo u t, totalIntegrand S (fun _ => c) u v x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro v hv
    have h0 : ∀ y, |totalForcing S (fun _ => c) v y| ≤ 0 := by
      simp [totalForcing_constant]
    have hb := S.abs_backward_le_exp hu hv.1.le h0 x
    rw [zero_mul, abs_nonpos_iff] at hb
    simp only [totalIntegrand, u, hb, mul_zero]
  exact (congrArg (r u * c + ·) he).trans (add_zero _)

/-- In particular, every innovation in the driving vector for a unit mark
vanishes and so does the centered initial test. -/
theorem totalCurve_one_driving (ht : 0 ≤ t) (n : ℕ) (ω : Noise M.toSamplerData n) :
    let w := totalCurve S t (fun _ => 1)
    S.generalDrivingNoise t (w 0) w n ω = 0 := by
  intro w
  have h0 : w 0 = fun _ => 1 := by
    simp [w, totalCurve_constant S ht le_rfl, min_eq_left ht, r]
  have hI (j : ℕ) : S.birthInnovation n j (w (((j+1:ℕ):ℝ) / population n)) ω = 0 := by
    have hN : 0 < population n := by unfold population; positivity
    have ha : 0 ≤ ((j+1:ℕ):ℝ) / population n := by positivity
    let c := r (min (((j+1:ℕ):ℝ) / population n) t) * 1
    let μ := S.survivorKernel n (S.live n ω j, (ω.2 j).1)
    have hi := S.integral_survivorKernel n (S.live n ω j) (ω.2 j).1
      (fun _ => c) measurable_const (B := |c|) (fun _ => le_rfl)
    change S.birthInnovation n j (totalCurve S t (fun _ => 1) _) ω = 0
    rw [totalCurve_constant S ht ha, RefreshSchedule.birthInnovation]
    change c - survivorRefreshMean M S.moves (S.live n ω j) (ω.2 j).1 (fun _ => c) = 0
    rw [← hi]
    simp
  have hN : (n:ℝ)+2 ≠ 0 := by positivity
  simp only [RefreshSchedule.generalDrivingNoise, h0, hI]
  simp [liveMean, Label, hN]

end ParticleReview
