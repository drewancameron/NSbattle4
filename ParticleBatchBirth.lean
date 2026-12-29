module

public import ParticleBatchHistory
public import ParticleBatchKernel
public import RefreshBirthKernel
public import EvidenceCovarianceRegular

/-! # Conditional births in a two-death batch

Condition on initialization, k complete batches and the order at batch k+1.
The one-child kernel uses the cloud after removing the first victim, in
the original order. Its own deletion removes the second victim. Both
children draw from this kernel independently, even with boundary ties. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling NestedSampling.ProofPlan EvidenceBounds
namespace ParticleReview.Batch
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

def childLaw (X : Label (n+1) → Point d) (o : OrderCode (n+1)) : Measure (Point d) :=
  S.survivorKernel n (reduced M X o,orderId n)

instance (X : Label (n+1) → Point d) (o : OrderCode (n+1)) : IsProbabilityMeasure (childLaw S X o) := by
  unfold childLaw
  infer_instance

/-- All N−2 surviving labels contribute with multiplicity. The walk accepts
only strict destinations, and can retain a seed at the cut. -/
def prediction (X : Label (n+1) → Point d) (o : OrderCode (n+1)) (f : Point d → ℝ) :=
  (∑ j : Fin (n+1), refreshProduct M S.moves (cut M X o) f (X (survivor M X o j))) / (n+1 : ℝ)

theorem integral_childLaw (X : Label (n+1) → Point d) (o : OrderCode (n+1))
    {f : Point d → ℝ} (hf : BB f) :
    (∫ y, f y ∂childLaw S X o) = prediction S X o f :=
  S.integral_survivorKernel n (reduced M X o) (orderId n) f hf.meas hf.bound.choose_spec

theorem childLaw_eq (X : Label (n+1) → Point d) (o : OrderCode (n+1)) :
    childLaw S X o = (blockLaw M n).map (draw S X o) := rfl

private def histDraw (n k : ℕ) (p : History M n k × Block M n) :=
  draw S (historyLive S n k p.1) p.1.2.2 p.2

private theorem histDraw_birth (n k : ℕ) (ω : Noise M n) :
    birth S n ω (k+1) = (histDraw S n k (history M n k ω,(ω.2 k).2.1),
      histDraw S n k (history M n k ω,(ω.2 k).2.2)) := by
  simp only [histDraw,historyLive_eq]
  rfl

private def histKernel (n k : ℕ) : Kernel (History M n k) (Point d) :=
  (S.survivorKernel n).comap
    (fun h => (reduced M (historyLive S n k h) h.2.2, orderId n))
    (((measurable_reduced M n).comp
      ((measurable_historyLive S n k).prodMk measurable_snd.snd)).prodMk measurable_const)

private instance (n k : ℕ) : IsMarkovKernel (histKernel S n k) := by
  unfold histKernel
  infer_instance

private theorem histKernel_eq (n k : ℕ) (h : History M n k) :
    histKernel S n k h = (blockLaw M n).map fun z => histDraw S n k (h,z) :=
  childLaw_eq S (historyLive S n k h) h.2.2

private theorem histKernel_apply (n k : ℕ) (ω : Noise M n) :
    histKernel S n k (history M n k ω) = childLaw S (live S n ω k) (ω.2 k).1 := by
  change childLaw S (historyLive S n k (history M n k ω)) (ω.2 k).1 = _
  rw [historyLive_eq]

private theorem measurable_histDraw (n k : ℕ) : Measurable (histDraw S n k) := by
  let G (p : History M n k × Block M n) := ((historyLive S n k p.1,p.1.2.2),p.2)
  have hm : Measurable G := (((measurable_historyLive S n k).comp measurable_fst).prodMk
    measurable_fst.snd.snd).prodMk measurable_snd
  have h := (measurable_draw S n).comp hm
  exact h

/-- One exceptional set per row and batch, simultaneously for all Borel sets
of pairs. Both factors use exactly the same pre-birth state. -/
theorem condDistrib_birth (n k : ℕ) :
    (fun ω => condDistrib (fun ξ => birth S n ξ (k+1)) (history M n k)
      (runLaw M n) (history M n k ω)) =ᵐ[runLaw M n]
      fun ω =>
        let P := childLaw S (live S n ω k) (ω.2 k).1
        P.prod P := by
  have hc := conditional_pair (X := history M n k) (Q := blockLaw M n)
    (W := fun ω => birth S n ω (k+1)) (U := fun ω => (ω.2 k).2)
    (history_fresh_preserving M n k) (measurable_histDraw S n k) (histDraw_birth S n k)
    (histKernel S n k) (histKernel_eq S n k)
  refine hc.trans (Filter.Eventually.of_forall fun ω => ?_)
  exact congrArg (fun P : Measure (Point d) => P.prod P) (histKernel_apply S n k ω)

/-- A bounded test of the pair may itself depend on the deletion history. -/
theorem condExp_birth_history (n k : ℕ)
    {f : History M n k × Point d × Point d → ℝ} (hf : BB f) :
    (runLaw M n)[fun ω => f (history M n k ω,birth S n ω (k+1)) |
      MeasurableSpace.comap (history M n k) inferInstance] =ᵐ[runLaw M n]
      fun ω =>
        let P := childLaw S (live S n ω k) (ω.2 k).1
        ∫ y, f (history M n k ω,y) ∂P.prod P := by
  have hm : Measurable (history M n k) := (history_fresh_preserving M n k).measurable.fst
  have hy := measurable_birth S n (k+1)
  obtain ⟨C,hC⟩ := hf.bound
  have hi : Integrable (fun ω => f (history M n k ω,birth S n ω (k+1))) (runLaw M n) :=
    .of_bound (hf.meas.comp (hm.prodMk hy)).aestronglyMeasurable C (ae_of_all _ fun ω => hC _)
  refine (condExp_prod_ae_eq_integral_condDistrib hm hy.aemeasurable hf.meas.stronglyMeasurable hi).trans ?_
  filter_upwards [condDistrib_birth S n k] with ω hω
  rw [hω]

theorem condExp_birth_mul (n k : ℕ) {f g : Point d → ℝ} (hf : BB f) (hg : BB g) :
    (runLaw M n)[fun ω => f (birth S n ω (k+1)).1 * g (birth S n ω (k+1)).2 |
      MeasurableSpace.comap (history M n k) inferInstance] =ᵐ[runLaw M n]
      fun ω =>
        let X := live S n ω k
        let o := (ω.2 k).1
        prediction S X o f * prediction S X o g := by
  refine (condExp_birth_history S n k ((hf.comp measurable_snd.fst).mul
    (hg.comp measurable_snd.snd))).trans (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [integral_prod_mul,integral_childLaw S _ _ hf,integral_childLaw S _ _ hg]

theorem condExp_birth_fst (n k : ℕ) {f : Point d → ℝ} (hf : BB f) :
    (runLaw M n)[fun ω => f (birth S n ω (k+1)).1 |
      MeasurableSpace.comap (history M n k) inferInstance] =ᵐ[runLaw M n]
      fun ω => prediction S (live S n ω k) (ω.2 k).1 f := by
  refine (condExp_birth_history S n k (hf.comp measurable_snd.fst)).trans
    (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [integral_fun_fst,probReal_univ,one_smul,integral_childLaw S _ _ hf]

theorem condExp_birth_snd (n k : ℕ) {f : Point d → ℝ} (hf : BB f) :
    (runLaw M n)[fun ω => f (birth S n ω (k+1)).2 |
      MeasurableSpace.comap (history M n k) inferInstance] =ᵐ[runLaw M n]
      fun ω => prediction S (live S n ω k) (ω.2 k).1 f := by
  refine (condExp_birth_history S n k (hf.comp measurable_snd.snd)).trans
    (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [integral_fun_snd,probReal_univ,one_smul,integral_childLaw S _ _ hf]

end ParticleReview.Batch
