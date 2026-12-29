module

public import ParticleTimeTravelCountTube
public import ParticleTimeTravelCountLevel
public import ParticleTimeTravelStep
import PriorMass

/-! # A witness from a midpoint label

The volume threshold is known at the midpoint. Once the final
population clears that threshold, the tube bound gives a separated
point in the midpoint cut. No measurable choice of this point is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- Worst live score after the completed event j. -/
def timeTravelMin (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => M.likelihood (live M.toSamplerData n ω j i))

theorem measurable_timeTravelMin (n j : ℕ) :
    Measurable[completedFiltration M.toSamplerData n j] (fun ω => timeTravelMin M n ω j) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := completedFiltration M.toSamplerData n j
  have hm (i : Label n) : Measurable (fun ω => M.likelihood (live M.toSamplerData n ω j i)) :=
    M.toSamplerData.likelihood_measurable.comp
      ((measurable_pi_apply i).comp (Rare.live_completed M.toSamplerData n j))
  exact (Continuous.finset_inf'_apply (s := Finset.univ) Finset.univ_nonempty
    (fun (i : Label n) _ => continuous_apply (A := fun _ : Label n => ℝ) i)).measurable.comp
      (Measurable.of_eval hm)

theorem time_travel_cut_iff (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) (x : Point d) :
    x ∈ timeTravelCut M n ω j ↔ timeTravelMin M n ω j ≤ M.likelihood x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => M.mass (live M.toSamplerData n ω j a))
  let y := live M.toSamplerData n ω j i
  have hmin : timeTravelMin M n ω j = M.likelihood y := by
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ i)) (Finset.le_inf' _ _ ?_)
    intro a _
    exact le_of_not_gt fun h => (M.likelihood_lt_iff_mass_lt _ _ |>.mp h).not_ge
      ((mass_live_le_currentMass M n ω j a).trans_eq hi)
  change M.mass x ≤ currentMass M n ω j ↔ _
  rw [show currentMass M n ω j = M.mass y from hi,hmin,← not_lt,← M.likelihood_lt_iff_mass_lt,
    not_lt]

/-- The threshold for one specified family, as a function of the
history through its founding event. -/
def timeTravelTarget (R ε : ℝ) (n j : ℕ) (i : Label n) (ω : Noise M.toSamplerData n) : ℝ :=
  timeTravelLevel M R ε (live M.toSamplerData n ω j i) (timeTravelMin M n ω j)

theorem measurable_timeTravelTarget (R ε : ℝ) (n j : ℕ) (i : Label n) :
    Measurable[completedFiltration M.toSamplerData n j] (timeTravelTarget M R ε n j i) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := completedFiltration M.toSamplerData n j
  have hp : Measurable (fun ω => live M.toSamplerData n ω j i) :=
    (measurable_pi_apply i).comp (Rare.live_completed M.toSamplerData n j)
  have hm : Measurable (fun ω => timeTravelMin M n ω j) := measurable_timeTravelMin M n j
  have h := (measurable_timeTravelLevel M R ε).comp (hp.prodMk hm)
  simp only [Function.comp_def] at h
  exact h

/-- Once every final score reaches the family's target, the midpoint
witness has the separation needed for the geometric step. -/
theorem time_travel_midpoint :
    ∃ C : ℝ, 0 < C ∧ ∀ {R ε : ℝ}, 0 < R → 0 < ε →
      ∀ (n : ℕ) (ω : Noise M.toSamplerData n) (k j : ℕ) (i : Label n),
      let p := live M.toSamplerData n ω k i
      ε ≤ timeTravelStrip M R p (timeTravelMin M n ω k) 1 →
      timeTravelTarget M R ε n k i ω ≤ timeTravelMin M n ω j →
      ∃ y ∈ timeTravelCut M n ω k, ‖y-p‖ ≤ 2*R ∧
        ∀ x ∈ timeTravelCut M n ω j, ε/(2*C*R^(d-1)) ≤ ‖y-x‖ := by
  obtain ⟨C,hC,h⟩ := time_travel_tube (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  refine ⟨C,hC,?_⟩
  intro R ε hR hε n ω k j i p hstrip hq
  let F := timeTravelCut M n ω j
  let u := ε/(2*C*R^(d-1))
  let q := timeTravelTarget M R ε n k i ω
  let s := timeTravelMin M n ω k
  have hm : timeTravelStrip M R p s q = ε := (timeTravelLevel_spec M hε hstrip).2.2
  have hu : 0 < u := by unfold u; positivity
  have ht := h F ⟨_,time_travel_mem M n ω j 0⟩ (isClosed_le M.continuous_mass continuous_const)
    (time_travel_cut_convex M n ω j) p hR hu
  have he : C*u*R^(d-1) = ε/2 := by unfold u; field_simp
  by_contra! hn
  have hsub : ball p (2*R) ∩ {y | s ≤ M.likelihood y ∧ M.likelihood y < q} ⊆
      ball p (2*R) ∩ {y | y ∉ F ∧ infDist y F ≤ u} := by
    rintro y ⟨hy,hs,hyq⟩
    have hy' : y ∈ timeTravelCut M n ω k := (time_travel_cut_iff M n ω k y).mpr hs
    have hb : ‖y-p‖ ≤ 2*R := (show ‖y-p‖ < 2*R by simpa [mem_ball,dist_eq_norm] using hy).le
    obtain ⟨x,hx,hxy⟩ := hn y hy' hb
    refine ⟨hy,fun hyF => hyq.not_ge (hq.trans ((time_travel_cut_iff M n ω j y).mp hyF)),
      (infDist_le_dist_of_mem hx).trans ?_⟩
    rw [dist_eq_norm]
    exact hxy.le
  have hf := measure_ne_top_of_subset (show _ ⊆ ball p (2*R) from
    inter_subset_left (t := {y | y ∉ F ∧ infDist y F ≤ u})) (measure_ball_lt_top (μ := volume)).ne
  have hh : ε ≤ ε/2 := hm.symm.trans_le ((measureReal_mono hsub hf).trans (ht.trans_eq he))
  linarith only [hε,hh]

end ParticleReview.Shrinking
