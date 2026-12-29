module

public import ParticleTimeTravelRow
public import ParticleTimeTravelClean

/-! # Clearing the initial highest likelihood on an ordinary epoch -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n : ℕ}

open Real

def timeTravelFirst (n j k : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | ∀ i, highest M n ω j < M.likelihood (live M.toSamplerData n ω (j+k) i)}

theorem measurable_timeTravelFirst (n j k : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n (j+k)] (timeTravelFirst M n j k) := by
  unfold timeTravelFirst
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt
    ((measurable_timeTravelHighest M n j).mono
      ((completedFiltration M.toSamplerData n).mono (Nat.le_add_right j k)) le_rfl)
    (M.toSamplerData.likelihood_measurable.comp
      ((measurable_pi_apply i).comp (Rare.live_completed M.toSamplerData n (j+k))))

theorem time_travel_first {α η : ℝ} (hα : 0 < α) (h1 : α ≤ 1)
    (j m : ℕ) {U : Set (Noise M.toSamplerData n)}
    (hU : MeasurableSet[completedFiltration M.toSamplerData n j] U)
    (ho : Disjoint U (timeTravelExceptional M α η n j)) :
    TravelCount (runLaw M.toSamplerData n)
      (fun t => completedFiltration M.toSamplerData n (j+t))
      (fun t => timeTravelTally M (fun ω => {x | highest M n ω j < M.likelihood x}) (j+t))
      (fun t => U ∩ timeTravelClean M α n j t ∩ (timeTravelFirst M n j t)ᶜ)
      (n+2) m (α^M.T) := by
  let D := M.toSamplerData
  let B (ω : Noise D n) := {x | highest M n ω j < M.likelihood x}
  have hB : MeasurableSet[(completedFiltration D n j).prod inferInstance]
      {p : Noise D n × Point d | p.2 ∈ B p.1} := by
    let : MeasurableSpace (Noise D n) := completedFiltration D n j
    have h : Measurable (fun ω => highest M n ω j) := measurable_timeTravelHighest M n j
    exact measurableSet_lt (h.comp measurable_fst) (D.likelihood_measurable.comp measurable_snd)
  refine time_travel_row M (pow_nonneg hα.le _) (pow_le_one₀ hα.le h1) B hB
    (fun _ _ hx _ hxy => lt_of_lt_of_le hx hxy) _ (fun _ => univ)
    (fun t _ => (((completedFiltration D n).mono (Nat.le_add_right j t) _ hU).inter
      (measurable_timeTravelClean M α n j t)).inter (measurable_timeTravelFirst M n j t).compl)
    ?_ ?_ (fun _ _ => MeasurableSet.univ) (fun _ _ => subset_univ _) ?_
  · intro t _ ω hw
    refine (timeTravelTally_lt M B).mpr ?_
    exact not_forall.mp hw.2
  · rintro t _ ω ⟨⟨hw,hc⟩,hn⟩
    exact ⟨⟨hw,timeTravelClean_anti M α n j (Nat.le_succ t) hc⟩,fun h =>
      hn fun i => (h i).trans_le (time_travel_rising M ω i (Nat.le_succ (j+t)))⟩
  intro t _
  filter_upwards [time_travel_clean M (α := α) (η := η) n j] with ω h
  intro hw _ X v f
  have hs := h (disjoint_left.mp ho hw.1.1) t hw.1.2
  have hg (i) (hi : highest M n ω j ≤ M.likelihood (X i)) :
      α^M.T ≤ replacementTest M (M.mass (X v)) f (X i) :=
    time_travel_kernel_growth M hα.le (victim_min D X (ω.2 (j+t)).1 i) (hs i hi)
      (measurableSet_lt measurable_const D.likelihood_measurable) (fun _ hy => hi.trans_lt hy)
  obtain ⟨i,hiv,hi⟩ := time_travel_top M ω j t
  exact ⟨fun a ha => hg a (le_of_lt ha),i,hiv,hg i hi⟩

end ParticleReview.Shrinking
