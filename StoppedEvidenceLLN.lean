module

public import StoppingConsistency
public import CompletedEvidenceLLN

/-! # First-order laws of the uncapped stopping rule -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

private theorem tendsto_union_bound {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) {A B C : ∀ n, Set (Ω n)}
    (ha : Tendsto (fun n => μ n (A n)) atTop (𝓝 0))
    (hb : Tendsto (fun n => μ n (B n)) atTop (𝓝 0))
    (hsub : ∀ n, C n ⊆ A n ∪ B n) :
    Tendsto (fun n => μ n (C n)) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ha.add hb) (fun _ => bot_le) (fun n =>
      (measure_mono (hsub n)).trans (measure_union_le _ _))

/-- Uniform consistency of the signed stopping gap at every completed grid event. -/
theorem stoppingGapConsistent_of_model (M : Model d) {δ H : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H) :
    StoppingGapConsistent M δ H := by
  intro ε hε
  let η := ε / (1+2*δ)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨G, hG, -, he⟩ := M.exists_continuous_likelihood_mass
  have hc : Continuous M.likelihood := (hG.comp M.continuous_mass).congr he
  let f := BoundedContinuousFunction.ofNormedAddCommGroup M.likelihood hc 1
    (fun x => by simpa [Real.norm_eq_abs,abs_of_pos (M.likelihood_pos x)] using M.likelihood_le_one x)
  apply tendsto_union_bound _ (completedEvidence_uniform_lln M hH hη) (particleObservableLLN M hH f hη)
  intro n ω hω
  obtain ⟨k, hk, hkbad⟩ := hω
  by_contra hgood
  have hevid : completedEvidenceError M H n ω < η := lt_of_not_ge fun h => hgood (Or.inl h)
  have hN : 0 < population n := by unfold population; positivity
  let t : ClockInterval H := ⟨(k:ℝ)/population n, div_nonneg (Nat.cast_nonneg _) hN.le, hk⟩
  have hgrid : completed n t = k := completed_grid n k
  have htime : k ≤ completed n H := Nat.le_floor (by simpa [mul_comm] using (div_le_iff₀ hN).mp hk)
  have hZ : |total M.toSamplerData n ω k - M.evidence| < η :=
    (Finset.le_sup' (fun j => |total M.toSamplerData n ω j - M.evidence|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le htime))).trans_lt hevid
  have hl : |fluidLiveMean M t M.likelihood - liveMean M.toSamplerData n ω k M.likelihood| < η := by
    apply lt_of_not_ge
    intro h
    exact hgood (Or.inr ⟨t, Or.inr (Or.inr (Or.inr (Or.inr (by simpa [hgrid,f] using h))))⟩)
  have hr : r t = remainingWeight n k := by simp [t,r,remainingWeight,population,neg_div]
  have hR : |liveRemainder M.toSamplerData n ω k - remainderCentre M t| < η := by
    have hC : remainderCentre M t = r t * fluidLiveMean M t M.likelihood := by
      unfold remainderCentre fluidLiveMean
      field_simp [show r t ≠ 0 from (Real.exp_pos _).ne']
    have hw : r t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1)
    rw [liveRemainder, ← hr, hC, ← mul_sub, abs_mul, abs_of_pos (show 0 < r t from Real.exp_pos _), abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans_lt hl
  have heq : stoppingGap M n ω δ k - stoppingGapCentre M δ t =
      (1+δ)*(liveRemainder M.toSamplerData n ω k - remainderCentre M t) -
        δ*(total M.toSamplerData n ω k - M.evidence) := by
    unfold stoppingGap stoppingGapCentre total
    rw [← deadCentre_add_remainderCentre M t]
    ring
  change ε ≤ |stoppingGap M n ω δ k - stoppingGapCentre M δ t| at hkbad
  rw [heq] at hkbad
  have hu := hkbad.trans (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1+δ), abs_of_pos hδ] at hu
  have hsum := add_lt_add (mul_lt_mul_of_pos_left hR (by linarith : 0 < 1+δ))
    (mul_lt_mul_of_pos_left hZ hδ)
  have hηε : η * (1+2*δ) = ε := div_mul_cancel₀ _ (by linarith)
  linarith [show (1+δ)*η + δ*η = ε by linarith only [hηε]]

/-- For any positive stopping ratio the uncapped first strict hit, scaled by the
population, converges to the unique positive crossing of the deterministic gap. -/
theorem stopIndexLLN (M : Model d) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (heq : remainderCentre M t = δ * deadCentre M t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(stopIndex M.toSamplerData n ω δ : ℝ)/population n - t|}) atTop (𝓝 0) :=
  tendsto_stopIndex_of_gapConsistent M hδ ht (lt_add_one t) heq
    (stoppingGapConsistent_of_model M hδ (by linarith)) ε hε

/-- The total reported at the uncapped first strict hit converges in row
probability to the evidence for every positive stopping ratio. -/
theorem stoppedEvidenceLLN (M : Model d) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |stoppedTotal M hδ n ω - M.evidence|})
      atTop (𝓝 0) := by
  obtain ⟨t, ht, heq, -⟩ := exists_unique_evidenceCrossing M hδ
  let H := t+1
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hlate := tendsto_lateHit_of_gapConsistent M hδ ht (lt_add_one t) heq
    (stoppingGapConsistent_of_model M hδ hH)
  apply tendsto_union_bound _ hlate (completedEvidence_uniform_lln M hH hε)
  intro n ω hω
  by_cases hk : completed n H < stopIndex M.toSamplerData n ω δ
  · exact Or.inl hk
  · apply Or.inr
    have htotal : stoppedTotal M hδ n ω = total M.toSamplerData n ω (stopIndex M.toSamplerData n ω δ) :=
      Option.some.inj ((reportedEvidence_of_pos M hδ n ω).symm.trans
        (reportedEvidence_of_hit _ _ _ _ (stopExists_of_pos M n ω hδ)))
    change ε ≤ |stoppedTotal M hδ n ω - M.evidence| at hω
    rw [htotal] at hω
    exact hω.trans (Finset.le_sup' (fun j => |total M.toSamplerData n ω j - M.evidence|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt hk))))

end NestedSampling
