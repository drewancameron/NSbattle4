module

public import EvidenceGridLocalError
public import EvidenceResponseTimeMesh

/-! # Accumulated error of the finite recursion against the exact response -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace NestedSampling
variable {d : ℕ}

private theorem integral_update_difference {a b H w m c B : ℝ}
    (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ H) (hw : 0 ≤ w) (hc : 0 ≤ c) (hB : 0 ≤ B)
    {A G L F : ℝ → ℝ} (hA : IntegrableOn A (Ioo a b)) (hG : IntegrableOn G (Ioo a b))
    (hL : IntegrableOn L (Ioo 0 H)) (hF : IntegrableOn F (Ioo 0 H))
    (hLp : ∀ s, 0 ≤ L s) (hFp : ∀ s, 0 ≤ F s)
    (h : ∀ s ∈ Ioo a b, |A s-G s| ≤ c+L s+F s+(if |r s-m| ≤ w then B else 0)) :
    |(∫ s in Ioo a b, A s) - ∫ s in Ioo a b, G s| ≤
      c*H+B*(2*Real.exp H*w)+(∫ s in Ioo 0 H, L s)+∫ s in Ioo 0 H, F s := by
  let S := Ioo a b
  have hsub : S ⊆ Ioo 0 H := Ioo_subset_Ioo ha hb
  have hL' := hL.mono_set hsub
  have hF' := hF.mono_set hsub
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [S, Real.volume_Ioo]⟩
  have hconst := integrable_const (μ := volume.restrict S) c
  have hm : MeasurableSet {s : ℝ | |r s-m| ≤ w} :=
    measurableSet_le (by unfold r; fun_prop) measurable_const
  have hi : IntegrableOn (fun s => if |r s-m| ≤ w then B else 0) S :=
    (integrable_const (μ := volume.restrict S) B).indicator hm
  have hmono := integral_mono_ae (hA.sub hG).abs (((hconst.add hL').add hF').add hi)
    ((ae_restrict_mem measurableSet_Ioo).mono h)
  change (∫ s in S, |A s-G s|) ≤ ∫ s in S, c+L s+F s+(if |r s-m| ≤ w then B else 0) at hmono
  have h₁ := integral_add ((hconst.add hL').add hF') hi
  have h₂ := integral_add (hconst.add hL') hF'
  have h₃ := integral_add hconst hL'
  simp only [Pi.add_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃, setIntegral_const, smul_eq_mul] at hmono
  have hvol : volume.real S ≤ H := by simp only [S, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab)]; linarith
  have hLfull := setIntegral_mono_set hL (ae_of_all _ hLp) (Filter.Eventually.of_forall fun _ hx => hsub hx)
  have hFfull := setIntegral_mono_set hF (ae_of_all _ hFp) (Filter.Eventually.of_forall fun _ hx => hsub hx)
  have hstrip := recordedGridCut_strip_integral_le H m hw hB ha hb
  rw [← integral_sub hA hG]
  refine abs_integral_le_integral_abs.trans (hmono.trans ?_)
  linarith [mul_le_mul_of_nonneg_right hvol hc]

/-- Pathwise truncation, mesh and fitted-cut errors at every recorded seed.
The two envelopes bound the replacement error on the likelihood and the
exact time-dependent continuation, respectively, on the physical cut. -/
theorem gridCorrectionDefect_bound_of_envelopes (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (n : ℕ) (X : Label n → Point d) {η : ℝ} (hη : 0 ≤ η)
    (hfit : ∀ a ∈ Icc (0:ℝ) 1, |fittedMass M X a-a| ≤ η)
    {j : ℕ} (hj : j ≤ completed n H) (x : Point d) {L F : ℝ → ℝ}
    (hLi : IntegrableOn L (Ioo 0 H)) (hFi : IntegrableOn F (Ioo 0 H))
    (hLp : ∀ s, 0 ≤ L s) (hFp : ∀ s, 0 ≤ F s)
    (hL : ∀ s ∈ Ioo 0 H, M.mass x < r s →
      |empiricalReplacementTest M X (r ((completed n s:ℝ)/population n)) M.likelihood x -
        replacementTest M (r s) M.likelihood x| ≤ L s)
    (hF : ∀ s ∈ Ioo 0 H, M.mass x < r s →
      |empiricalReplacementTest M X (r ((completed n s:ℝ)/population n)) (evidenceCorrection M s H) x -
        replacementTest M (r s) (evidenceCorrection M s H) x| ≤ F s) :
    |gridCorrectionDefect M X (completed n H) (fun i => evidenceCorrection M ((i:ℝ)/population n) H) j x| ≤
      ((3+H)*(1+H)+2*(2+H)*Real.exp H)*(η+1/population n) +
        (∫ s in Ioo 0 H, L s) + ∫ s in Ioo 0 H, F s := by
  let N := population n
  let k := completed n H
  let t (i : ℕ) := (i:ℝ)/N
  let W (i : ℕ) := evidenceCorrection M (t i) H
  let A (s : ℝ) := empiricalGridUpdate M X W (completed n s) x
  let G (s : ℝ) := r s * evidenceForcing M s x + positiveGenerator M s (evidenceCorrection M s H) x
  have hN : 0 < N := by unfold N population; positivity
  have ht (i : ℕ) : 0 ≤ t i := div_nonneg (Nat.cast_nonneg _) hN.le
  have hmono : Monotone t := fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hN.le
  have hk : t k ≤ H := (evidence_grid_time_bounds n hH).1
  have hjk := hmono hj
  have hsub : Ioo (t j) (t k) ⊆ Ioo 0 H := Ioo_subset_Ioo (ht j) hk
  have hAi : IntegrableOn A (Ioo (t j) (t k)) :=
    (integrableOn_evidence_grid_steps n k (fun i => empiricalGridUpdate M X W i x)).mono_set
      (Ioo_subset_Ioo_left (ht j))
  have hGi : IntegrableOn G (Ioo (t j) (t k)) :=
    (integrableOn_evidenceCorrectionGenerator M hH x).mono_set hsub
  have hpos : 0 ≤ (3+H)/N := by positivity
  have hwidth : 0 ≤ η+1/N := by positivity
  have hlocal (s) (hs : s ∈ Ioo (t j) (t k)) :
      |A s-G s| ≤ (3+H)/N+L s+F s+
        (if |r s-M.mass x| ≤ η+1/N then 2+H else 0) := by
    have hsH := hsub hs
    have hfloor := evidence_grid_time_bounds n hsH.1.le
    have hidx : completed n s < k := by
      apply Nat.floor_lt (mul_nonneg hN.le hsH.1.le) |>.mpr
      simpa [mul_comm] using (lt_div_iff₀ hN).mp hs.2
    have htime : t (completed n s+1) ≤ H := (hmono (Nat.succ_le_of_lt hidx)).trans hk
    have hnext : s ≤ t (completed n s+1) := by simpa only [t, Nat.cast_add, Nat.cast_one] using hfloor.2
    have hdist : t (completed n s+1)-s ≤ 1/N := by
      have hstart : t (completed n s) ≤ s := hfloor.1
      rw [show t (completed n s+1) = t (completed n s)+1/N by simp [t, Nat.cast_add, add_div]]
      linarith
    have hWF (y) : |W (completed n s+1) y - evidenceCorrection M s H y| ≤ (1+H)/N := by
      rw [abs_sub_comm]
      exact (abs_evidenceCorrection_start_sub_le M hsH.1.le hnext htime y).trans
        ((mul_le_mul_of_nonneg_left hdist (by linarith : 0 ≤ 1+H)).trans_eq (by ring))
    have he := empiricalGridUpdate_error_le M X hsH.1.le hH (A := (1+H)/N) (by positivity)
      (hLp s) (hFp s) x hfit W (evidenceCorrection M s H)
      (abs_evidenceCorrection_le M (ht _) htime) hWF (hL s hsH) (hF s hsH)
    convert he using 1
    dsimp only [N]; ring
  have hz := integral_update_difference hjk (ht j) hk hwidth hpos (by linarith : 0 ≤ 2+H)
    hAi hGi hLi hFi hLp hFp hlocal
  have hT : |W k x| ≤ (1+H)/N := by
    have hrem : H - t k ≤ 1/N := by
      have h := (evidence_grid_time_bounds n hH).2
      change H ≤ ((k:ℝ)+1)/N at h
      rw [add_div] at h
      change H - (k:ℝ)/N ≤ 1/N; linarith
    have h := abs_evidenceCorrection_start_sub_le M (ht k) hk le_rfl x
    rw [evidenceCorrection_terminal M hH x,sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hrem (by linarith : 0 ≤ 1+H)).trans_eq (by ring))
  have heq := evidenceCorrection_eq_add_integral M (ht j) hjk hk x
  change W j x = W k x + ∫ s in Ioo (t j) (t k), G s at heq
  have hnum := evidence_setIntegral_grid_steps n j k hj (fun i => empiricalGridUpdate M X W i x)
  change (∫ s in Ioo (t j) (t k), A s) = _ at hnum
  change |(1/N)*(∑ i ∈ Finset.Ico j k, empiricalGridUpdate M X W i x) - W j x| ≤ _
  rw [← hnum, heq, sub_add_eq_sub_sub_swap]
  refine (abs_sub ..).trans ((add_le_add hz hT).trans ?_)
  have hηN : 1/N ≤ η+1/N := le_add_of_nonneg_left hη
  calc
    _ = ((3+H)*H + (1+H))*(1/N) + 2*(2+H)*Real.exp H*(η+1/N) +
        (∫ s in Ioo 0 H, L s) + ∫ s in Ioo 0 H, F s := by ring
    _ ≤ _ := by
      have hcoef : ((3+H)*H + (1+H))*(1/N) ≤ (3+H)*(1+H)*(η+1/N) :=
        mul_le_mul (by nlinarith) hηN (by positivity) (by positivity)
      dsimp only [N] at *
      linarith [hcoef]

end NestedSampling
