module

public import ParticleBandResponse
import ParticleE2Acceptance
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Variance of the band response

The squared response to the initial cloud and the weighted squared
responses to the births of the first J sweeps form a right-endpoint Riemann
sum. Consecutive deletion weights have ratio exp (-1/N). The limit in the
population is `bandVariance`, which converges to `rareCoefficient` as the
number of sweeps grows. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling Set
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d)

/-- Right-endpoint Riemann sums with mesh 1/(n+2) on [0,J]. -/
theorem band_riemann_right {G : ℝ → ℝ} (J : ℕ) (hG : ContinuousOn G (Icc 0 (J:ℝ))) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range ((n+2)*J),
      G (((i+1:ℕ):ℝ) / ((n:ℝ)+2))) / ((n:ℝ)+2)) atTop (𝓝 (∫ s in (0:ℝ)..(J:ℝ), G s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hJ : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have hε' : 0 < ε / ((J:ℝ)+1) := div_pos hε (by positivity)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hG) _ hε'
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  refine ⟨m, fun n hn => ?_⟩
  have hN : (0:ℝ) < (n:ℝ)+2 := by positivity
  have hNδ : 1/((n:ℝ)+2) < δ := by
    rw [div_lt_comm₀ hN hδ]
    have : (m:ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  let a : ℕ → ℝ := fun k => (k:ℝ) / ((n:ℝ)+2)
  have ha0 (k : ℕ) : 0 ≤ a k := div_nonneg (Nat.cast_nonneg k) hN.le
  have haJ {k : ℕ} (hk : k ≤ (n+2)*J) : a k ≤ J := by
    rw [div_le_iff₀ hN]
    have : (k:ℝ) ≤ ((n+2)*J : ℕ) := Nat.cast_le.mpr hk
    push_cast at this
    linarith
  have hstep (k : ℕ) : a (k+1) - a k = 1/((n:ℝ)+2) := by
    simp only [a]
    push_cast
    ring
  have hle (k : ℕ) : a k ≤ a (k+1) := by linarith [hstep k, (one_div_pos.mpr hN).le]
  have hsub {k : ℕ} (hk : k < (n+2)*J) : uIcc (a k) (a (k+1)) ⊆ Icc 0 (J:ℝ) := by
    rw [uIcc_of_le (hle k)]
    exact Icc_subset_Icc (ha0 k) (haJ hk)
  have hint : ∀ k < (n+2)*J, IntervalIntegrable G volume (a k) (a (k+1)) :=
    fun k hk => (hG.mono (hsub hk)).intervalIntegrable
  have hsplit : ∫ s in (0:ℝ)..(J:ℝ), G s =
      ∑ k ∈ Finset.range ((n+2)*J), ∫ s in a k..a (k+1), G s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint]
    congr 1
    · simp [a]
    · simp only [a]
      push_cast
      field_simp
  have hterm : ∀ k ∈ Finset.range ((n+2)*J),
      G (((k+1:ℕ):ℝ) / ((n:ℝ)+2)) / ((n:ℝ)+2) - ∫ s in a k..a (k+1), G s =
        ∫ s in a k..a (k+1), (G (a (k+1)) - G s) := by
    intro k hk
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hint k (Finset.mem_range.mp hk)), intervalIntegral.integral_const, hstep k]
    simp only [a, smul_eq_mul]
    ring
  have hbound : ∀ k ∈ Finset.range ((n+2)*J),
      ‖∫ s in a k..a (k+1), (G (a (k+1)) - G s)‖ ≤ ε / ((J:ℝ)+1) * (1/((n:ℝ)+2)) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a k) (b := a (k+1)) (C := ε / ((J:ℝ)+1)) (f := fun s => G (a (k+1)) - G s)
      (fun s hs => by
        rw [uIoc_of_le (hle k)] at hs
        have hr : a (k+1) ∈ Icc 0 (J:ℝ) := ⟨ha0 _, haJ hk'⟩
        have hsI : s ∈ Icc 0 (J:ℝ) := ⟨(ha0 k).trans hs.1.le, hs.2.trans (haJ hk')⟩
        have hd : dist (a (k+1)) s < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          linarith [hstep k, hs.1]
        exact (hu _ hr _ hsI hd).le)
    rwa [hstep k, abs_of_nonneg (one_div_pos.mpr hN).le] at h
  rw [Real.dist_eq, Finset.sum_div, hsplit, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm]
  calc |∑ k ∈ Finset.range ((n+2)*J), ∫ s in a k..a (k+1), (G (a (k+1)) - G s)|
      ≤ ∑ k ∈ Finset.range ((n+2)*J), |∫ s in a k..a (k+1), (G (a (k+1)) - G s)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range ((n+2)*J), ε / ((J:ℝ)+1) * (1/((n:ℝ)+2)) :=
        Finset.sum_le_sum hbound
    _ = ε * ((J:ℝ) / ((J:ℝ)+1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp
    _ < ε := by
        have : (J:ℝ) / ((J:ℝ)+1) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        nlinarith

/-- The loss integral from s onward is the full integral minus the primitive. -/
theorem band_loss_split {s : ℝ} (hs : 0 ≤ s) :
    ∫ v in Ioi s, 1 - rareHolding M v x =
      (∫ v in Ioi (0:ℝ), 1 - rareHolding M v x) - ∫ v in (0:ℝ)..s, 1 - rareHolding M v x := by
  rw [← intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_rareLoss M (rareHolding_tail M) x le_rfl) hs]
  ring

theorem continuousOn_rareDecay : ContinuousOn (rareDecay M x) (Ici 0) := by
  have hh : Continuous (fun v : ℝ => Function.uncurry (rareHolding M) (v, x)) :=
    (continuous_rareHolding M).comp (continuous_id.prodMk continuous_const)
  have hc : Continuous (fun v => 1 - rareHolding M v x) := continuous_const.sub hh
  have hp : Continuous (fun s => ∫ v in (0:ℝ)..s, 1 - rareHolding M v x) :=
    intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
  have hg : Continuous (fun s => Real.exp (-2 * ((∫ v in Ioi (0:ℝ), 1 - rareHolding M v x) -
      ∫ v in (0:ℝ)..s, 1 - rareHolding M v x))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hp))
  refine hg.continuousOn.congr fun s hs => ?_
  simp only [rareDecay]
  rw [band_loss_split M x hs]

theorem bandResponse_zero_sq : (bandResponse M x 0)^2 = rareDecay M x 0 := by
  simp only [bandResponse, bandDamping, rareDecay, r, neg_zero, Real.exp_zero, one_mul]
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private theorem band_weight_aux (I : ℝ) (n i : ℕ) :
    (Real.exp (-(((i+1:ℕ):ℝ)/((n:ℝ)+2))) * Real.exp (-I))^2 / Real.exp (-(i:ℝ)/((n:ℝ)+2)) =
      Real.exp (-1/((n:ℝ)+2)) * (Real.exp (-(((i+1:ℕ):ℝ)/((n:ℝ)+2))) * Real.exp (-2*I)) := by
  have hN : ((n:ℝ)+2) ≠ 0 := by positivity
  have h1 : Real.exp (-(((i+1:ℕ):ℝ)/((n:ℝ)+2)))^2 =
      Real.exp (-1/((n:ℝ)+2)) * Real.exp (-(((i+1:ℕ):ℝ)/((n:ℝ)+2))) *
        Real.exp (-(i:ℝ)/((n:ℝ)+2)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have h2 : Real.exp (-I)^2 = Real.exp (-2*I) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [div_eq_iff (Real.exp_pos _).ne', mul_pow, h1, h2]
  ring

/-- Consecutive deletion weights contribute the factor exp (-1/N). -/
theorem bandResponse_sq_div (n i : ℕ) :
    (bandResponse M x (((i+1:ℕ):ℝ)/population n))^2 / remainingWeight n i =
      Real.exp (-1/((n:ℝ)+2)) * (r (((i+1:ℕ):ℝ)/((n:ℝ)+2)) *
        rareDecay M x (((i+1:ℕ):ℝ)/((n:ℝ)+2))) :=
  band_weight_aux _ n i

theorem band_response_variance (J : ℕ) :
    Tendsto (fun n => (bandResponse M x 0)^2 +
      (∑ i ∈ Finset.range (completed n J),
        (bandResponse M x (((i+1:ℕ):ℝ)/population n))^2 / remainingWeight n i) /
          population n) atTop (𝓝 (bandVariance M x J)) := by
  have hJ : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have hG : ContinuousOn (fun s => r s * rareDecay M x s) (Icc 0 (J:ℝ)) :=
    ((Real.continuous_exp.comp continuous_neg).continuousOn).mul
      ((continuousOn_rareDecay M x).mono Icc_subset_Ici_self)
  have hR := band_riemann_right J hG
  have hE : Tendsto (fun n : ℕ => Real.exp (-1/((n:ℝ)+2))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => -1/((n:ℝ)+2)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h1 := (Real.continuous_exp.tendsto 0).comp h0
    rw [Real.exp_zero] at h1
    exact h1
  have hI : ∫ s in (0:ℝ)..(J:ℝ), r s * rareDecay M x s =
      ∫ s in Ioo 0 (J:ℝ), r s * rareDecay M x s := by
    rw [intervalIntegral.integral_of_le hJ, integral_Ioc_eq_integral_Ioo]
  have h := tendsto_const_nhds (x := rareDecay M x 0) |>.add (hE.mul hR)
  rw [one_mul, hI] at h
  refine h.congr fun n => ?_
  have hc : completed n J = (n+2)*J := by
    unfold completed population
    rw [show ((n:ℝ)+2) * (J:ℝ) = (((n+2)*J : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [bandResponse_zero_sq, hc, Finset.sum_congr rfl (fun i _ => bandResponse_sq_div M x n i),
    ← Finset.mul_sum, mul_div_assoc]
  rfl

theorem band_variance_limit :
    Tendsto (bandVariance M x) atTop (𝓝 (rareCoefficient M x)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 (rareCoefficient_integrable M x)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (tendsto_const_nhds (x := rareDecay M x 0) |>.add h).congr fun J => ?_
  simp only [bandVariance]
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg J), integral_Ioc_eq_integral_Ioo]

end ParticleReview.Shrinking
