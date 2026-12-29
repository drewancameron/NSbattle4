module

public import ParticleTimeTravelSecondDefs

/-! # Filling the random upper set of a surviving midpoint family -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n : ℕ}

theorem time_travel_second {α η R : ℝ} (hα : 0 < α) (h1 : α ≤ 1)
    (hR : 0 ≤ R) (ht : M.proposal.real {g | R ≤ ‖g‖} ≤ α/4)
    (j B : ℕ) {U : Set (Noise M.toSamplerData n)}
    (hU : MeasurableSet[completedFiltration M.toSamplerData n j] U)
    (ho : Disjoint U (timeTravelExceptional M α η n j)) (i : Label n) :
    let ε := α/(4*timeTravelPeak M)
    TravelCount (runLaw M.toSamplerData n)
      (fun t => completedFiltration M.toSamplerData n (j+B+t))
      (fun t => timeTravelTally M (fun ω => {x | timeTravelTarget M R ε n (j+B) i ω ≤
        M.likelihood x}) (j+B+t))
      (fun t => U ∩ timeTravelRunning M α R ε n j B i t)
      (n+2) B (α^M.T / 2) := by
  intro ε
  let D := M.toSamplerData
  let J := j+B
  let q := timeTravelTarget M R ε n J i
  let W (ω : Noise D n) := {x | q ω ≤ M.likelihood x}
  have hW : MeasurableSet[(completedFiltration D n J).prod inferInstance]
      {p : Noise D n × Point d | p.2 ∈ W p.1} := by
    let : MeasurableSpace (Noise D n) := completedFiltration D n J
    have h : Measurable q := measurable_timeTravelTarget M R ε n J i
    exact measurableSet_le (h.comp measurable_fst) (D.likelihood_measurable.comp measurable_snd)
  have hh : α^M.T / 2 ≤ 1 := by linarith only [pow_le_one₀ hα.le h1 (n := M.T)]
  refine time_travel_row M (by positivity : 0 ≤ α^M.T/2) hh W hW
    (fun _ _ hx _ hxy => le_trans hx hxy) _ (timeTravelSurvives M n J · i)
    (fun t _ => (((completedFiltration D n).mono (show j ≤ j+B+t by omega) _ hU).inter
      (measurable_timeTravelRunning M α R ε n j B i t))) ?_
    (fun t _ => inter_subset_inter_right _ (timeTravelRunning_step M α R ε n j B i t))
    (fun t _ => measurable_timeTravelSurvives M n J t i)
    (fun t _ _ hw => time_travel_survives M n J t i hw.2.2.1) ?_
  · intro t _ ω hw
    refine (timeTravelTally_lt M W).mpr ?_
    by_contra! h
    have hq : timeTravelMin M n ω (J+t) < q ω := hw.2.2.2
    apply hq.not_ge
    exact Finset.le_inf' _ _ (fun a _ => show q ω ≤ M.likelihood (live D n ω (J+t) a) from h a)
  intro t _
  filter_upwards [time_travel_clean M (α := α) (η := η) n j] with ω h
  rintro ⟨hw,⟨hf,hc,hm⟩,_⟩ ⟨a,hav,ha⟩ X v f
  have hclean := h (disjoint_left.mp ho hw)
  have he : ε > 0 := by have := timeTravelPeak_pos M; unfold ε; positivity
  have hi := hclean B (timeTravelClean_anti M α n j (Nat.le_add_right B t) hc) i (hf i).le
  have hs := time_travel_strip_ready M hα hR ht (j+B) ω i hi
  have hq := (timeTravelLevel_spec M he hs).2.2
  have hg (p : Label n) : X p ∈ timeTravelH M α M.T := by
    have hu := hclean (B+t) hc p
    rw [← add_assoc j B t] at hu
    exact hu ((hf p).le.trans (time_travel_rising M ω p (Nat.le_add_right (j+B) t)))
  constructor
  · intro p hp
    exact (half_le_self (pow_nonneg hα.le _)).trans
      (time_travel_kernel_growth M hα.le (victim_min D X (ω.2 (J+t)).1 p) (hg p)
        (measurableSet_le measurable_const D.likelihood_measurable)
        (fun _ hy => le_trans hp hy.le))
  · have hav' : a ≠ v := by
      unfold victimLabel at hav
      rw [RefreshSchedule.gaussian_live] at hav
      exact hav
    have hs' : timeTravelMin M n ω J ≤ M.likelihood (X a) :=
      (time_travel_cut_iff M n ω J _).mp (time_travel_nested M n ω (Nat.le_add_right J t)
        (time_travel_mem M n ω (J+t) a))
    exact ⟨a,hav',time_travel_kernel_strip M hα (hg a) (victim_min D X (ω.2 (J+t)).1 a)
      hs' (time_travel_displacement M ω hm ha) ht hq.le⟩

end ParticleReview.Shrinking
