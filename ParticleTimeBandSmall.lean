module

public import ParticleTimeBandResidual
public import ParticleBandTotal
public import ParticleBandWeight
import all ParticleTimeBandResidual

/-! # Small marks leave a small residual on the band scale

Above the population mesh, the assigned live contribution of a mark at
the first strict hit, centred at its prior integral below the exact
crossing, is of the order of the bound on the mark times the band width.
One bound works for every measurable mark, including marks changing with
the row. The cut residual is divided by the bound to give a unit mark
supported strictly below the crossing rank. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- For each ε there is a positive bound B such that, eventually, every
measurable mark bounded by B has residual below ε band widths outside an
event of probability at most ε. -/
theorem time_band_small (M : Model d) {δ t : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ h : Point d → ℝ, Measurable h → (∀ y, |h y| ≤ B) →
      (runLaw M.toSamplerData n).real
        {ω | ε ≤ |timeBandResidual M δ t n h ω / bandWidth n (t n)|} ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨B₁, hB₁, h₁⟩ := band_total_mark M hδ hd hbig ht h3
  obtain ⟨B₂, hB₂, h₂⟩ := band_total M hδ hd hbig ht h3
  have h₃ := (band_weight_all M hδ hd ht one_pos).eventually_le_const h3
  have hC : 0 < B₁ + B₂ + 1 := by positivity
  obtain ⟨B, hB, hε⟩ : ∃ B : ℝ, 0 < B ∧ B * (B₁ + B₂ + 1) = ε :=
    ⟨ε / (B₁ + B₂ + 1), div_pos he hC, div_mul_cancel₀ _ hC.ne'⟩
  refine ⟨B, hB, ?_⟩
  filter_upwards [h₁, h₂, h₃] with n hn₁ hn₂ hn₃
  intro h hh bh
  have hR0 : 0 < r (t n) := Real.exp_pos _
  have hw := bandWidth_pos n (t n)
  have hcm : Measurable (cutTest M (r (t n)) h) :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hh measurable_const
  have hcb : ∀ x, |cutTest M (r (t n)) h x| ≤ B := fun x => by
    unfold cutTest
    split
    · exact bh x
    · rw [abs_zero]
      exact hB.le
  have e₁ := hn₁ (f := fun x => cutTest M (r (t n)) h x / B) (hcm.div_const B)
    (fun x => by rw [abs_div, abs_of_pos hB]; exact (div_le_one hB).mpr (hcb x))
    (fun x hx => by
      have hx' : ¬ M.mass x < r (t n) := not_lt.mpr (by linarith only [hx, hR0])
      simp [cutTest, hx'])
  have e₂ := hn₂ (r (t n)) ⟨hR0, by linarith only [hR0]⟩
  have hsub : {ω | ε ≤ |timeBandResidual M δ t n h ω / bandWidth n (t n)|} ⊆
      {ω | ∃ k : ℕ, B₁ * bandWidth n (t n) ≤
        |gridTotal (.gaussian M) (fun x => cutTest M (r (t n)) h x / B) n ω k -
          ∫ x, cutTest M (r (t n)) h x / B ∂M.prior|} ∪
      ({ω | ∃ k : ℕ, B₂ * bandWidth n (t n) ≤
        |gridTotal (.gaussian M) (rankMark M (r (t n))) n ω k - r (t n)|} ∪
       {ω | 1 * bandWidth n (t n) ≤
        |remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) - r (t n)|}) := by
    intro ω hω
    by_contra hbad
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_le] at hbad
    obtain ⟨b1, b2, b3⟩ := hbad
    have c1 := b1 (stopIndex M.toSamplerData n ω (δ n))
    have c2 := b2 (stopIndex M.toSamplerData n ω (δ n))
    rw [gridTotal_div, integral_div, ← sub_div, abs_div, abs_of_pos hB, div_lt_iff₀ hB] at c1
    have hbd := marked_residual_bound (.gaussian M) bh n
      (stopIndex M.toSamplerData n ω (δ n)) ω (r (t n))
    simp only [RefreshSchedule.gaussian_liveMean] at hbd
    change |timeBandResidual M δ t n h ω| ≤ _ at hbd
    rw [mem_ofPred_eq, abs_div, abs_of_pos hw, le_div_iff₀ hw] at hω
    have e : B₁ * bandWidth n (t n) * B +
        B * (B₂ * bandWidth n (t n) + 1 * bandWidth n (t n)) = ε * bandWidth n (t n) := by
      rw [← hε]
      ring
    linarith only [hω, hbd, c1, e, mul_lt_mul_of_pos_left (add_lt_add c2 b3) hB]
  exact (measureReal_mono hsub).trans (((measureReal_union_le _ _).trans (add_le_add e₁
    ((measureReal_union_le _ _).trans (add_le_add e₂ hn₃)))).trans_eq (by ring))

end ParticleReview.Shrinking
