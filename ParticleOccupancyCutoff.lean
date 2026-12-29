module

public import ParticleOccupancyFill
public import ParticleOccupancyScale
import CutoffFluctuationMoment
import StoppingMeasurability

/-! # The scale of the live maximum at and below the population mesh

The empty forbidden set gives high probability of clearing a large
scaled cut. The opposite tail comes from the historical count. Both
statements concern the same post-replacement cloud at the strict hit. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

private theorem upper_of_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : Ω → ℝ} {u η ε : ℝ} {S : Set Ω}
    (hq : Measurable q) (hs : ∀ ω ∈ S, q ω < u)
    (he : ε ≤ η/3) (h : (1-ε)*(1-ε) ≤ μ.real S + ε) :
    μ.real {ω | u ≤ q ω} ≤ η := by
  have heq : {ω | u ≤ q ω} = {ω | q ω < u}ᶜ :=
    by ext ω; simp only [mem_compl_iff,mem_ofPred_eq,not_lt]
  rw [heq,probReal_compl_eq_one_sub (measurableSet_lt hq measurable_const)]
  have hu : μ.real S ≤ μ.real {ω | q ω < u} := measureReal_mono hs
  linarith only [hu,h,he,sq_nonneg ε]

private theorem measurable_at_index {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℕ → ℝ) (hf : ∀ k, Measurable (fun ω => f ω k))
    {k : Ω → ℕ} (hk : Measurable k) : Measurable (fun ω => f ω (k ω)) :=
  (measurable_from_prod_countable_left (f := fun z : Ω × ℕ => f z.1 z.2) hf).comp
    (measurable_id.prodMk hk)

theorem measurable_occupancy_cutoff (n : ℕ) (ρ : ℝ) :
    Measurable (fun ω => currentMass M n ω (stopIndex M.toSamplerData n ω ρ)) :=
  measurable_at_index (currentMass M n) (measurable_currentMass M n)
    (measurable_stopIndex M.toSamplerData n ρ)

theorem occupancy_upper (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (D : ℝ) (hD : ∀ᶠ n in atTop, population n * δ n ≤ D) :
    ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | a / (population n * occupancyScale n (δ n)) ≤
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))} ≤ η := by
  intro η hη
  let ε := min (η/3) (1/2)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/2 := min_le_right ..
  have heη : ε ≤ η/3 := min_le_left ..
  have ht : 1-ε ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨H,c,_,hc,h⟩ := occupancy_fill M hδ hd D hD
  obtain ⟨m,hm,hfill⟩ := h (b := 0) le_rfl ht
  obtain ⟨a,ha,hg⟩ := occupancy_success hc hm he
  let A := fun _ : ℕ => (∅ : Set (Point d))
  have hA : ∀ n, MeasurableSet (A n) := fun _ => MeasurableSet.empty
  refine ⟨a,ha,?_⟩
  filter_upwards [occupancy_volume M δ hA ha,hfill ha ha he hA] with n hv hn
  have hzero : M.prior.real (occupancyInside M δ A a n) = 0 := by
    rw [occupancyInside, show A n = ∅ from rfl, empty_inter, measureReal_empty]
  have hvol := hv.2.2
  rw [hzero,mul_zero,zero_add] at hvol
  have hu := hn hvol.ge (by rw [hzero,mul_zero,zero_mul])
  rw [mul_zero,neg_zero,exp_zero,mul_one] at hu
  have hw := (mul_le_mul_of_nonneg_left hg ht.1.le).trans hu
  exact upper_of_lower (measurable_occupancy_cutoff M n (δ n)) (fun _ hω => hω.1) heη hw

/-- The scaled maximum lies in a fixed positive interval with arbitrarily
high probability. The right endpoint is excluded, so equality there still
counts as a failure to clear the strict cut. -/
theorem gaussian_occupancy_cutoff (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (D : ℝ) (hD : ∀ᶠ n in atTop, population n * δ n ≤ D) {η : ℝ} (hη : 0 < η) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω |
        population n * occupancyScale n (δ n) *
          currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) ∉ Ico a b} ≤ η := by
  obtain ⟨a,ha,hl⟩ := occupancy_lower M hδ hd (half_pos hη)
  obtain ⟨b,_,hu⟩ := occupancy_upper M hδ hd D hD _ (half_pos hη)
  refine ⟨a,max (a+1) b,ha,(lt_add_one _).trans_le (le_max_left ..),?_⟩
  filter_upwards [hl,hu] with n hn hn'
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hn hn').trans_eq (add_halves η)))
  intro ω hω
  by_contra h
  rw [mem_union,not_or] at h
  apply hω
  have hp := occupancyNorm_pos n (δ n)
  exact ⟨(div_le_iff₀' hp).mp (not_lt.mp h.1),
    ((lt_div_iff₀' hp).mp (not_le.mp h.2)).trans_le (le_max_right ..)⟩

/-- For a tolerance smaller than the population mesh by a diverging factor,
the population times the stopped maximum goes to zero in probability. -/
theorem submesh_cutoff (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ population n * currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))})
      atTop (𝓝 0) :=
  submesh_cutoff_of_upper M hδ hρ
    (occupancy_upper M hδ (mesh_tolerance_zero hρ) 1 (hρ.eventually_le_const zero_lt_one))

end ParticleReview.Shrinking
