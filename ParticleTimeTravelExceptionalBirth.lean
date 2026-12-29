module

public import ParticleTimeTravelExceptionalDefs
public import ParticleTimeEnergyExit
import ProofPlan
import RecordTies
import CutoffDynamics

/-! # A strict record at an exceptional start

If a possible seed was itself deleted, another possible victim ties
it. On the common event of injectivity of mass on recorded sites this
other label supplies exactly the same seed. Thus the site survives the
actual order, even without charging any probability for the order.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {α η p : ℝ} {i n j : ℕ}

/-- A best label whose site already permits the final holding phase. -/
def timeTravelLow (α : ℝ) (n j : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | ∃ a, wideBest M n a ω j ∧ timeTravelImprove M (live M.toSamplerData n ω j a) ≤ 2*α}

theorem measurable_timeTravelLow (α : ℝ) (n j : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n j] (timeTravelLow M α n j) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := completedFiltration M.toSamplerData n j
  unfold timeTravelLow
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun a => (measurable_wideBest M n a j).inter ?_
  exact measurableSet_le ((measurable_timeTravelImprove M).comp
    ((measurable_pi_apply a).comp (Rare.live_completed M.toSamplerData n j))) measurable_const

/-- A lower bound for the full walk given one eligible survivor. -/
def TravelForced (η p : ℝ) : Prop :=
  ∀ (x z : Point d) (A : Set (Point d)), MeasurableSet A →
    (∀ y ∈ A, M.likelihood z < M.likelihood y) →
    η ≤ timeTravelAccept M x A →
    p ≤ replacementTest M (M.mass z) (A.indicator (fun _ => 1)) x

private theorem travel_escape_birth (h : TravelForced M η p)
    {A : Set (Noise M.toSamplerData n)}
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hs : ∀ ω ∈ A, let X := live M.toSamplerData n ω j
      ∃ a b, a ≠ b ∧ M.likelihood (X b) ≤ M.likelihood (X a) ∧
        η ≤ timeTravelAccept M (X a) (timeTravelEscape M α i (highest M n ω j))) :
    p/(n+1:ℝ) * (runLaw M.toSamplerData n).real A ≤ (runLaw M.toSamplerData n).real
      (A ∩ timeTravelWeak M α i n (j+1)) := by
  let D := M.toSamplerData
  let B (ω : Noise D n) := timeTravelEscape M α i (highest M n ω j)
  have hB : MeasurableSet[(completedFiltration D n j).prod inferInstance]
      {w : Noise D n × Point d | w.2 ∈ B w.1} := by
    let : MeasurableSpace (Noise D n) := completedFiltration D n j
    exact (measurableSet_timeTravelEscape_joint M α i).preimage
      (((measurable_timeTravelHighest M n j).comp measurable_fst).prodMk measurable_snd)
  refine (time_travel_birth M j B hB (completed_le_deletionSigma D n j _ hA) ?_).trans
    (measureReal_mono ?_)
  swap
  · rintro ω ⟨hw,hb⟩
    obtain ⟨a,ha,he⟩ := energy_record_best M n j ω hb.1
    exact ⟨hw,a,ha,by rw [he]; exact hb.2⟩
  filter_upwards [ae_injOn_mass_recordedSites M n] with ω hinj
  intro hw
  let X := live D n ω j
  let v := victim D X (ω.2 j).1
  obtain ⟨a,b,hab,hle,ha⟩ := hs ω hw
  have hex : ∃ c, c ≠ v ∧ X c = X a := by
    by_cases h' : a = v
    · have he : M.likelihood (X a) = M.likelihood (X b) :=
        le_antisymm (by rw [h']; exact victim_min D X (ω.2 j).1 b) hle
      refine ⟨b,by rw [← h']; exact hab.symm,hinj j (live_mem_recordedSites D n ω j b)
        (live_mem_recordedSites D n ω j a) ?_⟩
      exact le_antisymm (le_of_not_gt fun h => he.not_gt ((M.likelihood_lt_iff_mass_lt _ _).mpr h))
        (le_of_not_gt fun h => he.not_lt ((M.likelihood_lt_iff_mass_lt _ _).mpr h))
    exact ⟨a,h',rfl⟩
  obtain ⟨c,hc,he⟩ := hex
  refine div_le_div_of_nonneg_right (le_trans ?_
    (time_travel_sum_single M (j := j) ω (B := B ω) c hc)) (by positivity)
  refine h (X c) (X v) (B ω) (measurableSet_timeTravelEscape M α i _) ?_ ?_
  · intro y hy
    exact lt_of_le_of_lt (Finset.le_sup' (fun a => M.likelihood (X a)) (Finset.mem_univ v)) hy.1
  rw [he]
  exact ha

theorem time_travel_possible_birth (h : TravelForced M η p)
    {A : Set (Noise M.toSamplerData n)}
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hs : A ⊆ timeTravelPossible M α η n j) :
    p/(n+1:ℝ) * (runLaw M.toSamplerData n).real A ≤ (runLaw M.toSamplerData n).real
      (A ∩ timeTravelWeak M α M.T n (j+1)) := by
  refine travel_escape_birth M h hA ?_
  intro ω hw X
  obtain ⟨o,a,ha⟩ := hs hw
  let v := victim M.toSamplerData X o
  exact ⟨v.succAbove a,v,Fin.succAbove_ne v a,victim_min M.toSamplerData X o _,ha⟩

theorem time_travel_weak_birth (h : TravelForced M η p) (hη : η ≤ α)
    {A : Set (Noise M.toSamplerData n)}
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hs : A ⊆ timeTravelWeak M α (i+1) n j \ timeTravelLow M α n j) :
    p/(n+1:ℝ) * (runLaw M.toSamplerData n).real A ≤ (runLaw M.toSamplerData n).real
      (A ∩ timeTravelWeak M α i n (j+1)) := by
  refine travel_escape_birth M h hA ?_
  intro ω hw X
  obtain ⟨⟨a,ha,hmiss⟩,hno⟩ := hs hw
  have hn : ¬ timeTravelImprove M (X a) ≤ 2*α := fun hx => hno ⟨a,ha,hx⟩
  obtain ⟨b,hb⟩ := exists_ne a
  refine ⟨a,b,hb.symm,(Finset.le_sup' (fun c => M.likelihood (X c))
    (Finset.mem_univ b)).trans_eq (Eq.symm ha),?_⟩
  rw [← show M.likelihood (X a) = highest M n ω j from ha]
  exact hη.trans ((time_travel_weak M hmiss).resolve_left hn).le

end ParticleReview.Shrinking
