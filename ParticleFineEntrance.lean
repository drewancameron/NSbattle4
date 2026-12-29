module

public import ParticleFineSurvival

/-! # The first-entry clock on the scale N R

Independence holds for any sequence of events that can be approximated
in probability by events on fixed prefixes. No convergence of the
conditional probabilities on exceptional prefixes is assumed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
open scoped symmDiff
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {a u c p : ℝ}

def FinePrefix (E : ∀ n, Set (Noise M.toSamplerData n)) : Prop :=
  ∀ {η : ℝ}, 0 < η → ∃ (J : ℕ) (F : ∀ n, Set (Noise M.toSamplerData n)),
    (∀ n, MeasurableSet[deletionSigma M.toSamplerData n (completed n J)] (F n)) ∧
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real (F n ∆ E n) ≤ η

theorem measurableSet_fineEmpty (δ : ℕ → ℝ) (a u : ℝ) (n : ℕ) :
    MeasurableSet (fineEmpty M δ a u n) := by
  unfold fineEmpty
  exact measurableSet_eq_fun ((measurable_strictCount_deletion ..).mono
    ((deletionSigma_le_completed_succ M.toSamplerData n _).trans ((completedFiltration M.toSamplerData n).le _))
    le_rfl) measurable_const

/-- Transfer a product estimate across a small symmetric difference. -/
theorem fine_event_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E F Z : Set Ω) {s η : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h : μ.real (F ∆ E) ≤ η) (hF : |μ.real (F ∩ Z) - s * μ.real F| < η) :
    |μ.real (E ∩ Z) - s * μ.real E| < η+η+η := by
  have hle : μ.real E ≤ μ.real F + η := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl h))
    exact fun x hx => or_iff_not_imp_left.mpr fun hn => Or.inr ⟨hx,hn⟩
  have hle' : μ.real F ≤ μ.real E + η := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl h))
    exact fun x hx => or_iff_not_imp_left.mpr fun hn => Or.inl ⟨hx,hn⟩
  have hi : μ.real (E ∩ Z) ≤ μ.real (F ∩ Z) + η := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl h))
    rintro x ⟨hx,hz⟩
    exact (em (x ∈ F)).imp (fun h => ⟨h,hz⟩) (fun hn => Or.inr ⟨hx,hn⟩)
  have hi' : μ.real (F ∩ Z) ≤ μ.real (E ∩ Z) + η := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl h))
    rintro x ⟨hx,hz⟩
    exact (em (x ∈ E)).imp (fun h => ⟨h,hz⟩) (fun hn => Or.inl ⟨hx,hn⟩)
  have hs' := mul_le_of_le_one_left (measureReal_nonneg.trans h) hs.2
  apply abs_lt.mpr
  constructor <;> linarith only [abs_lt.mp hF,hi,hi',hs',
    mul_le_mul_of_nonneg_left hle hs.1,mul_le_mul_of_nonneg_left hle' hs.1]

theorem fine_no_entry (hc : 0 < c) (hh : FineHazard M c)
    (hδ : ∀ n, 0 < δ n) (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ha : 0 < a) (hu : 0 < u) {E : ∀ n, Set (Noise M.toSamplerData n)}
    (hE : FinePrefix M E) (hP : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n))
      atTop (𝓝 p)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real (E n ∩ fineEmpty M δ a u n))
      atTop (𝓝 (exp (-(c*a*u)) * p)) := by
  let s := exp (-(c*a*u))
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨(exp_pos _).le,exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity))⟩
  suffices h : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n ∩ fineEmpty M δ a u n)
      - s * (runLaw M.toSamplerData n).real (E n)) atTop (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using h.add (hP.const_mul s)
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have he : 0 < η/3 := by positivity
  obtain ⟨J,F,hF,herr⟩ := hE he
  filter_upwards [herr,fine_survival M hc hh hδ hr ha hu J he] with n hn hg
  rw [Real.dist_eq,sub_zero]
  exact (fine_event_error _ _ _ _ hs hn (hg _ (hF n))).trans_eq (by ring)

theorem fine_entry (hc : 0 < c) (hh : FineHazard M c)
    (hδ : ∀ n, 0 < δ n) (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ha : 0 < a) (hu : 0 < u) {E : ∀ n, Set (Noise M.toSamplerData n)}
    (hE : FinePrefix M E) (hP : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n))
      atTop (𝓝 p)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real (E n \ fineEmpty M δ a u n))
      atTop (𝓝 ((1-exp (-(c*a*u))) * p)) := by
  rw [sub_mul,one_mul]
  refine (hP.sub (fine_no_entry M hc hh hδ hr ha hu hE hP)).congr fun n => ?_
  exact sub_eq_of_eq_add' (measureReal_inter_add_sdiff
    (μ := runLaw M.toSamplerData n) (s := E n) (measurableSet_fineEmpty ..)).symm

end ParticleReview.Shrinking
