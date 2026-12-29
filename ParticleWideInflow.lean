module

public import ParticleWideInflowBound
import all SimplexL2

/-! # Comparison of empirical inflow terms when the batch fraction vanishes

At batch j use the left-endpoint record and compare the next physical
threshold to the next deterministic grid mass. Each pathwise envelope
has expectation at most C tⱼ + ε on the physical row. The constant
does not depend on the unit-bounded Borel mark. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real NestedSampling
open scoped Topology
namespace ParticleReview.Growing.Wide
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem mean_le_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ ω, X ω ∂μ) ≤ lpNorm X 2 μ := by
  simpa using integral_mul_le_lpNorm_two hX (memLp_const (1:ℝ))

private theorem envelope_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Z A : Ω → ℝ} {B D L R t ε : ℝ}
    (hD : 0 ≤ D) (hR : 0 < R) (ht : 0 ≤ t)
    (mx : MemLp X 2 μ) (lx : lpNorm X 2 μ ≤ B)
    (ma : MemLp A 2 μ) (la : lpNorm A 2 μ ≤ L)
    (mz : MemLp Z 2 μ) (lz : lpNorm Z 2 μ < ε/4)
    (hsmall : (2/R)*(B*B) < ε/2) :
    let W ω := 2 * Z ω + (2/R) * (X ω * X ω) + 2 * t * (D * X ω + 3 * A ω)
    Integrable W μ ∧ (∫ ω, W ω ∂μ) ≤ 2 * (D * B + 3 * L) * t + ε := by
  intro W
  have ix := mx.integrable (by norm_num)
  have ia := ma.integrable (by norm_num)
  have iz := mz.integrable (by norm_num)
  have iq : Integrable (fun ω => X ω * X ω) μ := mx.integrable_mul mx
  have il : Integrable (fun ω => 2 * Z ω + (2/R) * (X ω * X ω)) μ :=
    (iz.const_mul 2).add (iq.const_mul (2/R))
  have ir : Integrable (fun ω => 2*t * (D * X ω + 3 * A ω)) μ :=
    ((ix.const_mul D).add (ia.const_mul 3)).const_mul (2*t)
  refine ⟨il.add ir,?_⟩
  unfold W
  rw [integral_add il ir, integral_add (iz.const_mul 2) (iq.const_mul (2/R)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add (ix.const_mul D) (ia.const_mul 3), integral_const_mul, integral_const_mul]
  have hz := (mean_le_norm mz).trans_lt lz
  have hq := (integral_mul_le_lpNorm_two mx mx).trans
    (mul_le_mul lx lx lpNorm_nonneg (lpNorm_nonneg.trans lx))
  have hr := (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2/R)).trans_lt hsmall
  have hd := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ((mean_le_norm mx).trans lx) hD)
    (mul_le_mul_of_nonneg_left ((mean_le_norm ma).trans la) (by norm_num : (0:ℝ) ≤ 3)))
    (by positivity : (0:ℝ) ≤ 2*t)
  linarith only [hz,hr,hd]

/-- The expected empirical inflow gap is at most linear in the observation
time plus an arbitrarily small remainder. Only the unscaled batch fraction
must vanish. The row from which the bound applies may depend on the mark. -/
theorem inflow_gap (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop, ∀ j, time (K n) j ≤ 1 →
        ∃ W : Noise M (K n) → ℝ, Integrable W (runLaw M (K n)) ∧
          (∫ ω, W ω ∂runLaw M (K n)) ≤ C * time (K n) j + ε ∧
          ∀ ω, |centeredRecord S (K n) ω j (cutTest M (threshold S (K n) ω j)
                  (refreshProduct M S.moves (threshold S (K n) ω j) f)) -
            centeredRecord S (K n) ω j (cutTest M (r (time (K n) (j+1)))
              (refreshProduct M S.moves (r (time (K n) (j+1))) f))| ≤ W ω := by
  obtain ⟨B,hB,hX⟩ := wordRecord_bound S (m := 2) hrev 2 (by decide) zero_le_one
  let L := historicalBinMomentBound M 1 2
  have hL : 0 ≤ L := by unfold L historicalBinMomentBound historyConcentrationConstant; positivity
  have hD : 0 ≤ driftCoefficient 1 := by unfold driftCoefficient; positivity
  refine ⟨2 * (driftCoefficient 1 * (B*9) + 3 * L), by positivity,?_⟩
  intro f hf bf ε hε
  let F : Fin 2 → Point d → ℝ := ![fun _ => 1, f]
  have hF : ∀ i, Measurable (F i) := by
    intro i; fin_cases i
    · exact measurable_const
    · exact hf
  have bF : ∀ i x, |F i x| ≤ 1 := by
    intro i; fin_cases i
    · simp [F]
    · exact bf
  have ht : Tendsto (fun R : ℝ => (2/R)*(B*9*(B*9))) atTop (𝓝 0) := by
    simpa using (Tendsto.const_div_atTop (𝕜 := ℝ) tendsto_id (2:ℝ)).mul_const (B*9*(B*9))
  obtain ⟨R,hR,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually_lt_const (half_pos hε))).exists
  let δ (n : ℕ) := R / sqrt (population n)
  have hd : Tendsto δ atTop (𝓝 0) := (tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop _
  have hδ (n : ℕ) : 0 ≤ δ n := by unfold δ; positivity
  filter_upwards [hp.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    near_inflow_source S K hp hrev hF bF hδ hd (show 0 < ε/4 by positivity)] with n hk hn
  obtain ⟨Z,hz,mz,lz,hZ⟩ := hn
  obtain ⟨X,hx,mx,lx,hX'⟩ := hX F hF bF 0 rfl 2 (K n) hk
  norm_num at mx lx
  let A := scaledAtom S (K n) 1
  have ma : MemLp A 2 (runLaw M (K n)) := by
    unfold A scaledAtom
    simpa using (lpNorm_scaled_historicalAtomMaximum_le_bins S (S.invariant_moves hrev)
      (K n) 2 (by decide) zero_le_one hk).1
  have la : lpNorm A 2 (runLaw M (K n)) ≤ L := by
    unfold A scaledAtom L
    simpa using lpNorm_scaled_historicalAtomMaximum_uniform_bins S (S.invariant_moves hrev)
      (K n) 2 (by decide) zero_le_one hk
  intro j hj
  obtain ⟨hi,hl⟩ := envelope_mean hD hR (time_nonneg (K n) j) mx lx ma la mz lz hsmall
  exact ⟨_,hi,hl,fun ω => inflow_bound S hrev hF bF rfl (K n) hk ω j hj
    (hx ω) (hz ω) hR (hX' ω) (hZ ω j hj)⟩

end ParticleReview.Growing.Wide
