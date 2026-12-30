module

public import ParticleWeightedPath
public import ParticleWeightedEnergy
public import ParticleWeightedFloor
public import ParticleWeightedFixed

/-! # Uniform root-population control of a centred radial tail

The event on the left includes the initial cloud and all completed
indices. The first term on the right is independent of the mark and
vanishes by the uniform rank law. The second uses only a prior second
moment and deterministic constants. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling Filter Topology
namespace ParticleReview.Intrinsic
open Menu

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {m : ℕ} {hm : 0 < m} (D : Run ν down hm) (C : Selector (ℝ × Y) Mix.Weight)
    {g : Y → ℝ} {H ε : ℝ}

theorem tail_bound (hH : 0 ≤ H) {f : ℝ → ℝ}
    (hf : Measurable f) (hi : Integrable f radial) (h0 : (∫ t, f t ∂radial) = 0)
    (h2 : Integrable (fun t => f t ^ 2) radial)
    (hs : ∀ t, r H / 4 ≤ tailRank t → f t = 0) (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1)
    (hε : 0 < ε) (n : ℕ) :
    let P := targetLaw (Plateau.witness m hm) (prior ν) n
    let F := fun x : ℝ × Y => f x.1 * g x.2
    P.real {ζ | ∃ j ≤ completed n H,
        ε ≤ |Real.sqrt (population n) * D.mixed.targetTotal C n ζ j F|} ≤
      P.real {ζ | ∃ k ≤ completed n H, ∃ o : OrderCode n,
        let X := D.mixed.targetLive C n ζ k
        down (X (victimRank down X o)) < r H / 4} +
      Real.exp (4*H) * (2 + m) * (∫ t, f t ^ 2 ∂radial) / ε^2 := by
  intro P F
  let I := ∫ t, f t ^ 2 ∂radial
  let E := fun X : Label n → ℝ × Y => tailEnergy F (m * I) X
  have hN : 0 < population n := by unfold population; positivity
  have hI : 0 ≤ I := integral_nonneg fun t => sq_nonneg _
  have hd : 0 ≤ m * I := by positivity
  have e0 (X) : 0 ≤ E X := add_nonneg
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg hN.le hd)
  obtain ⟨he,hei,he0⟩ := energy_start ν hf hi h0 h2 hg bg m n
  have h := history_max D C he e0 hei (q := 1 + 2 / (n+1:ℝ))
    (le_add_of_nonneg_right (by positivity)) (weighted_energy D C hf hi h0 h2 hs hg bg)
    (show 0 < population n * ε^2 by positivity) (completed n H)
  let S := {ζ | ∃ j ≤ completed n H,
      (∀ i < j, aboveFloor (r H / 4) (D.mixed.targetLive C n ζ i)) ∧
        population n * ε^2 ≤ E (D.mixed.targetLive C n ζ j)}
  have hS : P.real S ≤ Real.exp (4*H) * (2 + m) * I / ε^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ hN
    rw [mul_left_comm]
    refine h.trans ?_
    refine (mul_le_mul (energy_growth n hH) he0 (integral_nonneg e0)
      (Real.exp_pos _).le).trans_eq ?_
    unfold I
    ring
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ S).trans (add_le_add le_rfl hS))
  rintro ζ ⟨j,hj,hl⟩
  apply or_iff_not_imp_left.mpr
  intro ha
  have hgood (i) (hi : i < j) : aboveFloor (r H / 4) (D.mixed.targetLive C n ζ i) :=
    fun o => le_of_not_gt fun ho => ha ⟨i,hi.le.trans hj,o,ho⟩
  exact ⟨j,hj,hgood,total_energy D C hs hd hε ζ j hgood hl⟩

/-- One truncation level covers all row sizes. Above a fixed population
threshold use the rank law and the energy estimate. For the finitely many
remaining rows use pointwise convergence on the finite labelled paths. -/
theorem tail_small [MeasurableEq (ℝ × Y)] (hH : 0 ≤ H) {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, Measurable (f k)) (hi : ∀ k, Integrable (f k) radial)
    (h0 : ∀ k, (∫ t, f k t ∂radial) = 0)
    (h2 : ∀ k, Integrable (fun t => f k t ^ 2) radial)
    (hs : ∀ k t, r H / 4 ≤ tailRank t → f k t = 0)
    (hl : Tendsto (fun k => ∫ t, f k t ^ 2 ∂radial) atTop (𝓝 0))
    (hp : ∀ t, Tendsto (fun k => f k t) atTop (𝓝 0))
    (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1) (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ n,
      (targetLaw (Plateau.witness m hm) (prior ν) n).real {ζ | ∃ j ≤ completed n H,
        ε ≤ |Real.sqrt (population n) * D.mixed.targetTotal C n ζ j
          (fun x => f k x.1 * g x.2)|} ≤ η := by
  have h := (hl.const_mul (Real.exp (4*H) * (2 + m))).div_const (ε^2)
  simp only [mul_zero,zero_div] at h
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((weighted_floor D C hH).eventually_lt_const (half_pos hη))
  have hfixed (n : ℕ) := fixed_tail D C (f := fun k x => f k x.1 * g x.2)
    (fun k => ((hf k).comp measurable_fst).mul (hg.comp measurable_snd))
    (fun x => by simpa only [zero_mul] using (hp x.1).mul_const (g x.2)) n (completed n H) hε
  filter_upwards [h.eventually_lt_const (half_pos hη),
    (eventually_all_finset (Finset.range N)).2 fun n _ => (hfixed n).eventually_lt_const hη]
    with k hk hsmall n
  rcases lt_or_ge n N with hn | hn
  · exact (hsmall n (Finset.mem_range.mpr hn)).le
  have hn := hN n hn
  refine (tail_bound D C hH (hf k) (hi k) (h0 k) (h2 k) (hs k) hg bg hε n).trans ?_
  exact (add_le_add hn.le hk.le).trans_eq (add_halves η)

end ParticleReview.Intrinsic
