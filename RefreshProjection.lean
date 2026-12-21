module

public import RefreshTests

/-! # Field projections and the full covariance for ordered refreshment products -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling
variable {d m l : ℕ}

/-- The record family carries the chosen refreshment list. All other projections
use the same base leaves, mass clock and physical shell traces. -/
def refreshProjectField (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (F : RefreshTests M Rs m l) (X : ℝ → (Point d → ℝ) → ℝ) (t : ℝ) : Coord m l → ℝ
  | .record i => X t (F.record i)
  | .cut i => X t (cutTest M (r t) (F.base i))
  | .current | .revealed => -(r t) * X t (cutTest M (r t) (fun _ => 1))
  | .currentClock | .revealedClock => X t (cutTest M (r t) (fun _ => 1))
  | .live i => liveProjection M X t (F.base i)
  | .evidence => r t * X t M.likelihood +
      ∫ s in Ioo 0 t, evidenceIntegrand M X s

/-- Apply both observations to one covariance kernel. Two evidence slots retain
the nested time integrals. -/
def refreshLimitCov (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (F : RefreshTests M Rs m l) (t : ℝ) (c : Coord m l) (v : ℝ) (c' : Coord m l) : ℝ :=
  refreshProjectField M Rs F
    (fun u f => refreshProjectField M Rs F (refreshXiCov M Rs u f) v c') t c

/-- Projection uses the field only on bounded Borel arguments, including every
evaluation in the integrated evidence coordinate. -/
theorem refreshProjectField_congr (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (F : RefreshTests M Rs m l)
    {X Y : ℝ → (Point d → ℝ) → ℝ}
    (h : ∀ s f, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) → X s f = Y s f)
    (t : ℝ) (c : Coord m l) :
    refreshProjectField M Rs F X t c = refreshProjectField M Rs F Y t c := by
  have hbase s i := h s _ (F.continuous_base i).measurable (F.bounded_base i)
  have hcut (s : ℝ) (i : Fin l) :
      X s (cutTest M (r s) (F.base i)) = Y s (cutTest M (r s) (F.base i)) := by
    apply h
    · exact Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
        (F.continuous_base i).measurable measurable_const
    · obtain ⟨B,hb⟩ := F.bounded_base i
      refine ⟨B, fun x => ?_⟩
      unfold cutTest
      split
      · exact hb x
      · simpa using (abs_nonneg _).trans (hb x)
  have hone (s : ℝ) : X s (cutTest M (r s) (fun _ => 1)) =
      Y s (cutTest M (r s) (fun _ => 1)) := by
    simpa only [F.one_eq] using hcut s F.oneIndex
  have hlive s i : liveProjection M X s (F.base i) = liveProjection M Y s (F.base i) := by
    simp only [liveProjection, hbase, hcut, hone]
  have hL (s : ℝ) : X s M.likelihood = Y s M.likelihood := by
    simpa only [F.likelihood_eq] using hbase s F.likelihoodIndex
  have he (s : ℝ) : evidenceIntegrand M X s = evidenceIntegrand M Y s := by
    have he' := hlive s F.likelihoodIndex
    rw [F.likelihood_eq] at he'
    rw [evidenceIntegrand,evidenceIntegrand,hL,he']
  have hr (i : Fin m) := h t _ (F.record_measurable_bound hRs i).1
    (F.record_measurable_bound hRs i).2
  cases c <;> simp only [refreshProjectField,hr,hcut,hone,hlive,hL,he]

theorem refreshProjectField_gaussian_eq_projectField (M : Model d) (F : Tests M m l)
    (X : ℝ → (Point d → ℝ) → ℝ) (t : ℝ) (c : Coord m l) :
    refreshProjectField M (List.replicate M.T (metropolisKernel M.toSamplerData 0))
      F.toRefresh X t c = projectField M F X t c := by
  cases c <;> rfl

theorem refreshLimitCov_gaussian_eq_limitCov (M : Model d) (F : Tests M m l)
    (t : ℝ) (c : Coord m l) (v : ℝ) (c' : Coord m l) :
    refreshLimitCov M (List.replicate M.T (metropolisKernel M.toSamplerData 0))
      F.toRefresh t c v c' = limitCov M F t c v c' := by
  unfold refreshLimitCov limitCov
  rw [← refreshProjectField_gaussian_eq_projectField M F]
  apply refreshProjectField_congr M _ (gaussianRefreshList_markov M)
  rintro s f hf ⟨B,bf⟩
  rw [← refreshProjectField_gaussian_eq_projectField M F]
  apply refreshProjectField_congr M _ (gaussianRefreshList_markov M)
  rintro u g hg ⟨C,bg⟩
  exact refreshXiCov_gaussian_eq_xiCov M s f u g hf hg bf bg

theorem RefreshTests.refreshLimitCov_eq_limitCov {M : Model d}
    (F : RefreshTests M (List.replicate M.T (metropolisKernel M.toSamplerData 0)) m l)
    (t : ℝ) (c : Coord m l) (v : ℝ) (c' : Coord m l) :
    refreshLimitCov M (List.replicate M.T (metropolisKernel M.toSamplerData 0))
      F t c v c' = limitCov M F.toTests t c v c' :=
  refreshLimitCov_gaussian_eq_limitCov M F.toTests t c v c'

end NestedSampling
