module

public import ParticleLateNoiseMoment
import all BirthSourceMoments

/-! # Maximal second moment over the infinite late run

Apply Doob's argument to the discounted innovation at every terminal
event and pass to the limit using a deterministic bound on each row.
The final bound is uniform over rows and needs no reversibility.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking

private def runningMax {Ω : Type*} (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | k+1 => fun ω => max (runningMax X k ω) |X (k+1) ω|

private theorem maximal_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {F : Filtration ℕ ‹MeasurableSpace Ω›}
    (hX : Martingale X F μ) (h0 : ∀ ω, X 0 ω = 0)
    {B A : ℝ} (hb : ∀ k ω, |X k ω| ≤ B) (ha : ∀ k, (∫ ω, X k ω ^ 2 ∂μ) ≤ A) :
    let Y := fun ω => ⨆ k, |X k ω|
    MemLp Y 2 μ ∧ (∫ ω, Y ω ^ 2 ∂μ) ≤ 4 * A := by
  intro Y
  let U := runningMax X
  have hle (k ω) : |X k ω| ≤ U k ω := by
    cases k with
    | zero => simp [U,runningMax,h0]
    | succ k => exact le_max_right _ _
  have huN (k ω) : 0 ≤ U k ω := (abs_nonneg _).trans (hle k ω)
  have huB (k ω) : U k ω ≤ B := by
    induction k with
    | zero => exact (abs_nonneg _).trans (hb 0 ω)
    | succ k ih => exact max_le ih (hb _ _)
  have huM (k : ℕ) : Measurable[F k] (U k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      exact (ih.mono (F.mono (Nat.le_succ k)) le_rfl).max
        (continuous_abs.measurable.comp (hX.stronglyAdapted (k+1)).measurable)
  have huI (k : ℕ) : MemLp (U k) 2 μ := .of_bound
    ((huM k).mono (F.le k) le_rfl).aestronglyMeasurable B
    (ae_of_all _ fun ω => (abs_of_nonneg (huN k ω)).trans_le (huB k ω))
  have hxI (k : ℕ) : MemLp (X k) 2 μ := .of_bound (hX.integrable k).aestronglyMeasurable B
    (ae_of_all _ (hb k))
  have hfin (J : ℕ) : (∫ ω, U J ω ^ 2 ∂μ) ≤ 4 * A := by
    let W := fun ω => |X J ω|
    have hwI : MemLp W 2 μ := by simpa only [W,← Real.norm_eq_abs] using (hxI J).norm
    have hprod (k : ℕ) : Integrable (fun ω => U k ω * W ω) μ := (huI k).integrable_mul hwI
    have hpartial (k : ℕ) (hk : k ≤ J) :
        (∫ ω, U k ω ^ 2 ∂μ) ≤ 2 * ∫ ω, U k ω * W ω ∂μ := by
      induction k with
      | zero => simp [U,runningMax]
      | succ k ih =>
        let w := fun ω => U (k+1) ω - U k ω
        have hwN (ω) : 0 ≤ w ω := sub_nonneg.mpr (le_max_left _ _)
        have hwM : Measurable[F (k+1)] w := (huM _).sub ((huM k).mono (F.mono (Nat.le_succ k)) le_rfl)
        have hwB (ω) : |w ω| ≤ B := by
          rw [abs_of_nonneg (hwN ω)]
          exact (sub_le_self _ (huN k ω)).trans (huB _ ω)
        have hweight := integral_weight_mul_abs_le hX hk hwM hwN hwB
        have hdiff : (∫ ω, U (k+1) ω ^ 2 ∂μ) - (∫ ω, U k ω ^ 2 ∂μ) ≤
            2 * ∫ ω, w ω * |X (k+1) ω| ∂μ := by
          rw [← integral_sub (huI _).integrable_sq (huI _).integrable_sq, ← integral_const_mul]
          apply integral_mono ((huI _).integrable_sq.sub (huI _).integrable_sq)
            ((((hX.integrable _).abs.bdd_mul ((hwM.mono (F.le _) le_rfl).aestronglyMeasurable)
              (ae_of_all _ hwB))).const_mul _)
          intro ω
          change (max (U k ω) |X (k+1) ω|)^2 - (U k ω)^2 ≤
            2*((max (U k ω) |X (k+1) ω| - U k ω) * |X (k+1) ω|)
          rcases le_total |X (k+1) ω| (U k ω) with h | h
          · simp [max_eq_left h]
          · rw [max_eq_right h]; nlinarith only [sq_nonneg (|X (k+1) ω| - U k ω)]
        change _ ≤ ∫ ω, (U (k+1) ω - U k ω) * W ω ∂μ at hweight
        simp_rw [sub_mul] at hweight
        rw [integral_sub (hprod _) (hprod _)] at hweight
        linarith only [hdiff,hweight,ih (Nat.le_of_succ_le hk)]
    have hpoint : (∫ ω, 2 * (U J ω * W ω) ∂μ) ≤
        ∫ ω, (U J ω)^2 / 2 + 2 * (X J ω)^2 ∂μ := by
      apply integral_mono ((hprod J).const_mul _) (((huI J).integrable_sq.div_const _).add
        ((hxI J).integrable_sq.const_mul _))
      intro ω
      change 2 * (U J ω * |X J ω|) ≤ (U J ω)^2 / 2 + 2 * (X J ω)^2
      nlinarith only [sq_nonneg (U J ω-2*|X J ω|),sq_abs (X J ω)]
    rw [integral_const_mul,integral_add ((huI J).integrable_sq.div_const _)
      ((hxI J).integrable_sq.const_mul _),integral_div,integral_const_mul] at hpoint
    linarith only [hpoint,hpartial J le_rfl,ha J]
  have hYm : Measurable Y := Measurable.iSup fun k =>
    continuous_abs.measurable.comp ((hX.stronglyAdapted k).measurable.mono (F.le _) le_rfl)
  have hY (ω) : ‖Y ω‖ ≤ B := by
    rw [Real.norm_of_nonneg (show 0 ≤ Y ω from Real.iSup_nonneg fun _ => abs_nonneg _)]
    exact ciSup_le fun k => hb k ω
  refine ⟨MemLp.of_bound hYm.aestronglyMeasurable B (ae_of_all _ hY),?_⟩
  have ht (ω) : Tendsto (fun k => U k ω) atTop (𝓝 (Y ω)) := by
    have hmono : Monotone fun k => U k ω := monotone_nat_of_le_succ fun _ => le_max_left _ _
    have hh : BddAbove (range fun k => U k ω) := ⟨B,forall_mem_range.mpr fun _ => huB _ _⟩
    have hh' : BddAbove (range fun k => |X k ω|) := ⟨B,forall_mem_range.mpr fun _ => hb _ _⟩
    have he : (⨆ k, U k ω) = Y ω := by
      apply le_antisymm
      · apply ciSup_le
        intro k
        induction k with
        | zero => exact (abs_nonneg _).trans (le_ciSup hh' 0)
        | succ k ih => exact max_le ih (le_ciSup hh' _)
      · exact ciSup_le fun k => (hle k ω).trans (le_ciSup hh k)
    rw [← he]
    exact tendsto_atTop_ciSup hmono hh
  refine le_of_tendsto' (x := atTop) ?_ hfin
  refine tendsto_integral_of_dominated_convergence (fun _ => B^2)
    (fun k => (huI k).integrable_sq.aestronglyMeasurable) (integrable_const _) ?_
    (ae_of_all _ fun ω => (ht ω).pow 2)
  intro k
  exact ae_of_all _ fun ω => by
    simpa only [Real.norm_eq_abs,abs_sq] using pow_le_pow_left₀ (huN k ω) (huB k ω) 2

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ} {B : ℝ}

def lateNoiseSup (f : Point d → ℝ) (n j : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ k, |lateNoise S f n j k ω|

theorem le_lateNoiseSup (bf : ∀ x, |f x| ≤ B)
    (n j k : ℕ) (ω : Noise M.toSamplerData n) :
    |lateNoise S f n j k ω| ≤ lateNoiseSup S f n j ω :=
  le_ciSup (f := fun i => |lateNoise S f n j i ω|)
    ⟨_,forall_mem_range.mpr fun i => abs_lateNoise_le S bf n j i ω⟩ k

/-- Supremum before the L² norm, over the entire remaining run. -/
theorem lateNoiseSup_bound (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) (n j : ℕ) :
    MemLp (lateNoiseSup S f n j) 2 (runLaw M.toSamplerData n) ∧
    lpNorm (lateNoiseSup S f n j) 2 (runLaw M.toSamplerData n) ≤ 2 * B * remainingWeight n j := by
  have h := lateNoise_martingale S hf bf n j
  obtain ⟨hm,hu⟩ := maximal_sq h (fun ω => by simp [lateNoise]) (abs_lateNoise_le S bf n j)
    (integral_lateNoise_sq_le S hf bf n j)
  have hB := (abs_nonneg _).trans (bf 0)
  have hw : 0 ≤ remainingWeight n j := (Real.exp_pos _).le
  have hmeas : Measurable (lateNoiseSup S f n j) :=
    Measurable.iSup fun k => continuous_abs.measurable.comp
      ((h.stronglyAdapted k).measurable.mono ((completedFiltration M.toSamplerData n).le _) le_rfl)
  refine ⟨hm,(sq_le_sq₀ lpNorm_nonneg (by positivity)).mp ?_⟩
  rw [lpNorm_two_sq_eq_integral_sq _ hmeas]
  exact hu.trans_eq (by ring)

end ParticleReview.Shrinking
