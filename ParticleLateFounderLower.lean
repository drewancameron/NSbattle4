module

public import ParticleLateFounderCover
public import ParticleLateFamilyEarly
public import ParticleLateFamilyImmigrant

/-! # A macroscopic live family around time log N

At time log N minus any fixed nonnegative offset, the largest live
fraction is bounded away from zero in probability. The fraction may
depend on the desired probability. Founders are inherited through all
accepted moves and ties. -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ}

private theorem cover_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E U V W : Set Ω} {η : ℝ}
    (hU : μ.real U ≤ η/3) (hV : μ.real V ≤ η/3) (hW : μ.real W ≤ η/3)
    (hs : ∀ ω, ω ∉ U → ω ∉ V → ω ∉ W → ω ∈ E) :
    1 - η ≤ μ.real E := by
  have h : (univ : Set Ω) ⊆ E ∪ (U ∪ (V ∪ W)) := by
    intro ω _
    by_contra! hω
    simp only [mem_union,not_or] at hω
    exact hω.1 (hs ω hω.2.1 hω.2.2.1 hω.2.2.2)
  have hl := (measureReal_mono (μ := μ) h).trans (measureReal_union_le ..)
  rw [probReal_univ] at hl
  linarith only [hl,hU,hV,hW,measureReal_union_le (μ := μ) U (V ∪ W),
    measureReal_union_le (μ := μ) V W]

theorem gaussian_family_population (M : Model d) {b η : ℝ} (hb : 0 ≤ b) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, 1 - η ≤ (runLaw M.toSamplerData n).real {ω |
      ∃ i, ε * population n ≤ familyLiveCount (.gaussian M) n
        (completed n (log (population n) + -b)) i ω} := by
  obtain ⟨c,C,hc,hC,hq⟩ := gaussian_cutoff_upper M
  obtain ⟨D,hD,he⟩ := gaussian_family_early M
  obtain ⟨F,hF,hi⟩ := gaussian_family_immigrant M
  let A := max (exp (b+1) / c) (3*C / η)
  have hA : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left ..)
  have hAc : exp (b+1) ≤ c * A := (div_le_iff₀' hc).mp (le_max_left ..)
  have hAC : C / A ≤ η/3 := by
    have hv : 3*C ≤ A * η := (div_le_iff₀ hη).mp (le_max_right ..)
    rw [div_le_iff₀ hA]; linarith
  have hx : Tendsto (fun l : ℕ => exp (-l:ℝ)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨J,hJ⟩ := ((hx.const_mul (2*F*A)).eventually_lt_const
    (show 2*F*A*0 < η/3 by rw [mul_zero]; positivity)).exists
  let B := 3 * D * A * exp (2*J:ℝ) / η
  have hB : 0 < B := by unfold B; positivity
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨1 / (2*B),by positivity,?_⟩
  filter_upwards [hN.eventually (eventually_ge_atTop A),hq,founder_window hb J] with n hn hu hw
  let k := completed n (log (population n) + -b)
  let j := completed n J
  let a := A / population n
  have hp : 0 < population n := by unfold population; positivity
  have ha : 0 < a := div_pos hA hp
  have ha' : a ≤ 1 := (div_le_one hp).mpr hn
  have hNa : population n * a = A := mul_div_cancel₀ A hp.ne'
  obtain ⟨hjk,hk,hv,hi',he'⟩ := hw
  have hvol : remainingWeight n k ≤ c * a := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm,hNa]
    exact hv.trans hAc
  have h₁ := hu k ha ha' hk hvol
  rw [hNa] at h₁
  have h₂ := he n j ⟨ha.le,ha'⟩ hB
  rw [mul_assoc D,hNa] at h₂
  have h₂' : D * A * exp ((j:ℝ)/(n+1)) / B ≤ η/3 := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by positivity :
      0 ≤ D*A)) hB.le).trans
    rw [div_le_iff₀ hB]
    unfold B
    field_simp
    exact le_of_eq (by ring)
  have h₃ := hi n j k hjk ⟨ha.le,ha'⟩
  have h₃' : F*a*exp (((k:ℝ)-j)/(n+1)) ≤ η/3 := by
    apply (mul_le_mul_of_nonneg_left hi' (show 0 ≤ F*a by positivity)).trans
    apply le_trans _ hJ.le
    rw [← hNa]
    exact le_of_eq (by ring)
  refine cover_probability (h₁.trans hAC) (h₂.trans h₂') (h₃.trans h₃') ?_
  intro ω hω hv' hi''
  obtain ⟨i,_,h⟩ := founder_cover (.gaussian M) hB ω (lt_of_not_ge hω)
    (le_of_not_gt hv') (lt_of_not_ge hi'')
  exact ⟨i,h⟩

end ParticleReview.Shrinking
