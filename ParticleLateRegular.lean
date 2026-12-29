module

public import ParticleLateDrift
public import RefreshBalance
import RefreshPredictionDrift
import RefreshGaussian
import RefreshGaussianRows

/-! # Late prediction for reversible schedules

A pointwise Lipschitz estimate for the ordered product near zero
suffices. All attempts still use the actual seed, in their given order.
The product need not itself be reversible. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {C v : ℝ} {f : Point d → ℝ}

/-- Only the reference volume v must be small. The realized cutoff q
can be anywhere in the nonnegative half-line. -/
structure ScheduleBound (S : RefreshSchedule M) (C : ℝ) : Prop where
  rev : S.Reversible
  pos : 0 < C
  change : ∀ {v q : ℝ}, 0 ≤ v → 2*v ≤ r 1 → 0 ≤ q →
    ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) → ∀ x,
      |refreshProduct M S.moves q f x - refreshProduct M S.moves v f x| ≤ C * |q-v|

theorem WalkBound.schedule (h : WalkBound M C) : ScheduleBound (.gaussian M) C := by
  refine ⟨RefreshSchedule.gaussian_reversible M,h.pos,?_⟩
  intro v q hv hv' hq f hf bf x
  rw [RefreshSchedule.gaussian_moves,refreshProduct_gaussian_eq_replacementTest M _ _ hf bf,
    refreshProduct_gaussian_eq_replacementTest M _ _ hf bf]
  exact h.change hv hv' hq hf bf x

private theorem zero_product (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (g : Point d → ℝ) :
    refreshProduct M Rs 0 g = g := by
  induction Rs with
  | nil => rfl
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    change refreshStep M R 0 (refreshProduct M Rs 0 g) = _
    rw [ih hRs]
    have hn (y) : ¬M.mass y < 0 := ENNReal.toReal_nonneg.not_gt
    funext x
    simp [refreshStep,hn]

variable (S : RefreshSchedule M)

def scheduledMove (f : Point d → ℝ) (v : ℝ) (x : Point d) :=
  refreshProduct M S.moves v f x - f x

theorem measurable_scheduledMove (hf : Measurable f) (v : ℝ) :
    Measurable (scheduledMove S f v) :=
  (measurable_refreshProduct M S.moves S.markov_moves v hf).sub hf

theorem scheduledMove_zero (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ 1) (v : ℝ) :
    ∫ x, cutTest M v (scheduledMove S f v) x ∂M.prior = 0 := by
  let U := {x | M.mass x < v}
  have hm : MeasurableSet U := measurableSet_lt M.measurable_mass measurable_const
  have hi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ bf)
  have hj : Integrable (refreshProduct M S.moves v f) M.prior :=
    .of_bound (measurable_refreshProduct M S.moves S.markov_moves v hf).aestronglyMeasurable 1
      (ae_of_all _ (abs_refreshProduct_le M S.moves S.markov_moves v bf))
  change (∫ x, U.indicator (refreshProduct M S.moves v f - f) x ∂M.prior) = 0
  rw [integral_indicator hm]
  simp only [Pi.sub_apply]
  rw [integral_sub (hj.integrableOn (s := U)) hi.integrableOn,
    setIntegral_refreshProduct M _ S.markov_moves (S.reversible_moves hrev) v hf bf,sub_self]

variable {S}

theorem ScheduleBound.mark (h : ScheduleBound S C) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ 1) (hv : 0 ≤ v) (hs : 2*v ≤ r 1) (x : Point d) :
    |scheduledMove S f v x| ≤ C * v := by
  have hh := h.change hv hs le_rfl hf bf x
  rw [zero_product S.moves S.markov_moves,zero_sub,abs_neg,abs_of_nonneg hv,abs_sub_comm] at hh
  exact hh

theorem ScheduleBound.drift (h : ScheduleBound S C) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ 1) (n i : ℕ) (ω : Noise M.toSamplerData n)
    (hs : 2 * remainingWeight n i ≤ r 1) :
    let v := remainingWeight n i
    |predictiveGap S f n ω i| ≤
      (2 / population n + |S.liveMean n ω i (scheduledMove S f v)|) +
        C * |S.currentMass n ω i - v| := by
  intro v
  let q := S.currentMass n ω i
  let P := survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 f
  let L := S.liveMean n ω i
  let R := fun a => refreshProduct M S.moves a f
  have hP : |P - L (R q)| ≤ 2 / population n := by
    simpa only [mul_one] using S.abs_survivorRefreshMean_sub_liveProduct n ω i bf
  have hL (u w : Point d → ℝ) :
      L (fun x => u x - w x) = L u - L w := by
    simp only [L,RefreshSchedule.liveMean,Finset.sum_sub_distrib,sub_div]
  have hR : |L (R q) - L (R v)| ≤ C * |q-v| := by
    rw [← hL]
    exact abs_liveMean S (h.change (show 0 ≤ v from (Real.exp_pos _).le) hs
      (S.currentMass_bounds n ω i).1 hf bf) n ω i
  change |P - L f| ≤ (2 / population n + |L (fun x => R v x - f x)|) + _
  rw [hL]
  exact (abs_sub_le _ (L (R q)) _).trans
    ((add_le_add hP ((abs_sub_le _ (L (R v)) _).trans
      (add_le_add hR le_rfl))).trans_eq (by ring))

end ParticleReview.Shrinking
