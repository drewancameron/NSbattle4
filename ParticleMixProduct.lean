module

public import ParticleMixKernel
import all ParticleAdaptiveVariation

/-! # Variation of the strict product with the mixture weight

At each attempt the choice of proposal precedes the strict test. The
attempts can have different pairs of kernels. Telescoping over the ordered
list costs at most twice the change in weight per attempt, uniformly over
the cut and the starting point, including seeds tied at the cut. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Mix
variable {d : ℕ} {M : Model d}

/-- The strict step is affine in the mixing weight, also at the endpoints. -/
theorem refreshStep_eq (M : Model d) (p : Weight) (K : Bool → Kernel (Point d) (Point d))
    (hK : ∀ b, IsMarkovKernel (K b)) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : Point d) :
    refreshStep M (kernel p K) a f x =
      p.val * refreshStep M (K true) a f x + (1-p.val) * refreshStep M (K false) a f x := by
  let g y := if M.mass y < a then f y else f x
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  have hi (b : Bool) : Integrable g (K b x) := by
    let := hK b
    refine .of_bound hg.aestronglyMeasurable B (ae_of_all _ fun y => ?_)
    unfold g
    split <;> exact hb _
  unfold refreshStep
  rw [kernel_apply,integral_add_measure ((hi true).smul_measure ENNReal.ofReal_ne_top)
    ((hi false).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal p.2.1,ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2),
    smul_eq_mul,smul_eq_mul]

theorem step_lipschitz (M : Model d) (K : Bool → Kernel (Point d) (Point d))
    (hK : ∀ b, IsMarkovKernel (K b)) (p q : Weight) (a : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (x : Point d) :
    |refreshStep M (kernel p K) a f x - refreshStep M (kernel q K) a f x| ≤
      2 * |p.val - q.val| := by
  have h (b : Bool) : |refreshStep M (K b) a f x| ≤ 1 := by
    let := hK b
    exact abs_refreshStep_le M _ a hb x
  rw [refreshStep_eq M p K hK a hf hb,refreshStep_eq M q K hK a hf hb]
  let v (b : Bool) := refreshStep M (K b) a f x
  have hu : |v true - v false| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (h true) (h false)).trans_eq (by norm_num))
  calc
    _ = |(v true - v false) * (p.val - q.val)| := by unfold v; congr 1; ring
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

variable (S : Bool → RefreshSchedule M) (R : Weight → RefreshSchedule M)
    (he : ∀ p j, (R p).kernel j = kernel p (fun b => (S b).kernel j))

include he in
theorem list_lipschitz (p q : Weight) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (l : List (Fin M.T)) (x : Point d) :
    |refreshProduct M (l.map (R p).kernel) a f x -
      refreshProduct M (l.map (R q).kernel) a f x| ≤ 2 * l.length * |p.val - q.val| := by
  induction l generalizing x with
  | nil => simp [refreshProduct]
  | cons j l ih =>
    let F (w : Weight) := refreshProduct M (l.map (R w).kernel) a f
    have hm (w : Weight) : ∀ K ∈ l.map (R w).kernel, IsMarkovKernel K := by
      intro K hK
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hK
      exact (R w).markov i
    have hF (w) : Measurable (F w) := measurable_refreshProduct M _ (hm w) a hf
    have bF (w) : ∀ y, |F w y| ≤ 1 := abs_refreshProduct_le M _ (hm w) a hb
    let := (R p).markov j
    rw [List.length_cons,Nat.cast_succ]
    change |refreshStep M ((R p).kernel j) a (F p) x -
      refreshStep M ((R q).kernel j) a (F q) x| ≤ _
    refine (abs_sub_le _ (refreshStep M ((R p).kernel j) a (F q) x) _).trans ?_
    have ht := step_test_contraction M ((R p).kernel j) a (hF p) (hF q) (bF p) (bF q) ih x
    have hs := step_lipschitz M (fun b => (S b).kernel j) (fun b => (S b).markov j)
      p q a (hF q) (bF q) x
    rw [← he p j,← he q j] at hs
    exact (add_le_add ht hs).trans_eq (by ring)

include he in
/-- The full product estimate applies simultaneously to the Borel unit ball. -/
theorem product_lipschitz (p q : Weight) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (x : Point d) :
    |refreshProduct M (R p).moves a f x - refreshProduct M (R q).moves a f x| ≤
      2 * M.T * |p.val - q.val| := by
  simpa only [RefreshSchedule.moves,List.ofFn_eq_map,List.length_finRange] using
    list_lipschitz S R he p q a hf hb (List.finRange M.T) x

end ParticleReview.Mix
