module

public import ParticleGrowingMoment
import CenteredClassError

/-! # Uniform error of the physical drift comparison

G4.25 and G4.43–45 for batches eventually removing at most half
of the population. The tied survivors and the quadratic density error can
both be removed with one row L² bound. It controls all bounded Borel
marks in the unit ball simultaneously. The strict test and the signed
prior strip are still evaluated at the realized cut.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling Real
open scoped Topology
namespace ParticleReview.Growing
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- One envelope works for all grid indices with left endpoint through H
and for every unit-bounded Borel test, including the constant one. -/
theorem drift_approximation (hrev : S.Reversible) (K : ∀ n, Width n)
    (hk : ∀ᶠ n in atTop, fraction (K n) ≤ 1/2) {H : ℝ} (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ W : Noise M (K n) → ℝ, 0 ≤ W ∧ MemLp W 2 (runLaw M (K n)) ∧
      lpNorm W 2 (runLaw M (K n)) < ε ∧
      ∀ ω j, time (K n) j ≤ H → ∀ f : Point d → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
        let q := threshold S (K n) ω j
        let P := refreshProduct M S.moves q f
        |(1 - fraction (K n)) * predictiveDrift S (K n) ω j f -
          (centeredRecord S (K n) ω j (cutTest M q P) +
            sqrt (population n) * priorShift M (K n) j q f)| ≤ W ω := by
  obtain ⟨B,hB,h⟩ := fluctuations_bound S hrev 4 (by decide) hH
  have hA : Tendsto (fun n => lpNorm (scaledAtom S (K n) H) 2 (runLaw M (K n))) atTop (𝓝 0) := by
    unfold scaledAtom
    simpa using tendsto_lpNorm_scaled_historicalAtomMaximum_bins S
      (S.invariant_moves hrev) K hk 2 (by decide) hH
  have hQ : Tendsto (fun n => exp H ^ 2 / sqrt (population n) * (B*B)) atTop (𝓝 0) := by
    simpa using ((tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop
      (exp H ^ 2)).mul_const (B*B)
  have hsmall := (hQ.add hA).eventually_lt_const (show (0:ℝ)+0 < ε by simpa using hε)
  filter_upwards [hsmall, hk] with n hn hkn
  obtain ⟨Z,hz,hm,hl,hZ⟩ := h (K n) hkn (f := fun _ => 1) measurable_const (fun _ => by simp)
  norm_num at hm hl
  obtain ⟨hi,hu⟩ := lpNorm_mul_four_four_le hm hm
  let s := sqrt (population n)
  let c := exp H ^ 2 / s
  have hs : 0 < s := by unfold s population; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have ha : MemLp (scaledAtom S (K n) H) 2 (runLaw M (K n)) := by
    unfold scaledAtom
    simpa using (lpNorm_scaled_historicalAtomMaximum_le_bins S (S.invariant_moves hrev)
      (K n) 2 (by decide) hH hkn).1
  refine ⟨c • (Z*Z) + scaledAtom S (K n) H, fun ω =>
    add_nonneg (mul_nonneg hc (mul_self_nonneg _)) (scaledAtom_nonneg S (K n) H ω),
    (hi.const_smul c).add ha, ?_, ?_⟩
  · refine lt_of_le_of_lt ((lpNorm_add_le (hi.const_smul c) (by norm_num)).trans ?_) hn
    rw [lpNorm_const_smul, nnnorm_of_nonneg hc]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul hl hl lpNorm_nonneg hB)) hc) le_rfl
  intro ω j hj f hf hb q P
  let T := boundary S (K n) ω j P
  let L := priorShift M (K n) j q f
  let X := centeredRecord S (K n) ω j (cutTest M q P)
  let a := r (time (K n) (j+1))
  have hgap : s * |q-a| ≤ Z ω := (hZ ω j hj).2.1
  have hbound : s * ((q-a)^2 / r (time (K n) j)^2 * 1) ≤ c * (Z ω * Z ω) := by
    calc
      _ = exp (time (K n) j)^2 / s * (s * |q-a|)^2 := by
        rw [mul_one, div_eq_mul_inv, ← inv_pow, show (r (time (K n) j))⁻¹ = exp (time (K n) j)
          by simp [r,exp_neg], mul_pow, sq_abs]
        field_simp
      _ ≤ _ := by
        rw [← sq (Z ω)]
        exact mul_le_mul (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr hj) _) hs.le)
          (pow_le_pow_left₀ (mul_nonneg hs.le (abs_nonneg _)) hgap 2) (sq_nonneg _) hc
  have ht : |s*T| ≤ scaledAtom S (K n) H ω := by
    rw [abs_mul, abs_of_pos hs]
    have b := abs_boundary_le S (K n) ω j (abs_refreshProduct_le M S.moves S.markov_moves q hb)
    rw [mul_one] at b
    exact mul_le_mul_of_nonneg_left (b.trans (recordMean_le_historicalAtomMaximum S (K n) _ ω
      (index_le_ceil (K n) j hj) q)) hs.le
  apply (abs_sub_le _ (X+s*(T+L)) _).trans
  refine add_le_add ((drift_remainder S (K n) ω j hrev hf hb).trans hbound) ?_
  change |X+s*(T+L)-(X+s*L)| ≤ _
  rwa [show X+s*(T+L)-(X+s*L) = s*T by ring]

end ParticleReview.Growing
