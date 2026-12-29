module

public import ParticleTimeLargeGaussian

/-! # Exact projection of a rescaled mesh endpoint

The rank variable is centred at its own mass u. The time projection
multiplies it by the peak coefficient. At the critical exponent the
rescaling is one, so the evidence variance is unchanged. At smaller
exponents there is no evidence contribution in this fixed-mass law.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology

namespace ParticleReview.Shrinking.TimeClosure

private theorem large_charFun_shift (P : Measure ℝ) (a b c s : ℝ) :
    charFun (P.map (fun y => a * (y - b))) (s*c) =
      Complex.exp ((-(a*s*c) * b : ℝ) * Complex.I) * charFun P (a*s*c) := by
  rw [charFun_apply_real,integral_map (by fun_prop) (by fun_prop),
    charFun_apply_real,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

variable {d : ℕ} (M : Model d)

/-- The variable tested against the rank law at mass u. -/
def largeRankValue (u : Ioi (0:ℝ)) (y : ℝ) :=
  u.val^((1:ℝ)/2-peakExponent M) * (y - u.val^peakExponent M / (peakExponent M + 1))

/-- Variance of the Gaussian coordinate of the limiting time projection. -/
def largeNoiseVariance : ℝ :=
  (if peakExponent M = 1/2 then 1/M.evidence else 0)^2 * lateVariance M

theorem large_rank_memLp (hdim : 4*M.b ≤ (d:ℝ)) (u : Ioi (0:ℝ)) :
    MemLp id 2 (rankLaw M u) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hdim,hd])
  exact (time_rank_rows M (peakExponent_pos M) hp (fun _ => u) u tendsto_const_nhds).2.1

private theorem large_noise_scale (u s : ℝ) :
    let a := u^((1:ℝ)/2-peakExponent M)
    a^2 * (if (d:ℝ) = 4*M.b then lateVariance M / M.evidence^2 else 0) =
      largeNoiseVariance M ∧
    -((if (d:ℝ) = 4*M.b then a*s / M.evidence else 0)^2/2) * lateVariance M =
      -(s^2/2) * largeNoiseVariance M := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hiff : peakExponent M = 1/2 ↔ (d:ℝ) = 4*M.b := by
    unfold peakExponent
    rw [div_eq_iff hd.ne']
    constructor <;> intro h <;> linarith only [h]
  dsimp only [largeNoiseVariance]
  by_cases h : (d:ℝ) = 4*M.b
  · simp only [hiff.mpr h,sub_self,Real.rpow_zero,h,ite_true]
    constructor <;> ring
  · simp only [ite_eq_right h,ite_eq_right (mt hiff.mp h)]
    constructor <;> ring

/-- The scaled mesh time has exactly the three tests of the projected
rank law. The transform identity uses the independent product in
`meshTimeLaw_charFun`, and both moment identities use the same product. -/
theorem large_mesh_test (x : Point d) (hdim : 4*M.b ≤ (d:ℝ)) {ρ : ℝ} (hr : 0 < ρ)
    (u : Ioi (0:ℝ)) (hu : u.val = ρ * M.evidence) (s : ℝ) :
    largeTest (meshEndpointLaw M x hr : Measure ℝ)
      (fun y => u.val^((1:ℝ)/2-peakExponent M) * id y) s =
    largeNoisyTest (rankLaw M u) (largeRankValue M u)
      (meshPeakCoefficient M x) (largeNoiseVariance M) s := by
  have he : u = ⟨ρ * M.evidence,meshMass_pos M hr⟩ := Subtype.ext hu
  subst u
  let v : Ioi (0:ℝ) := ⟨ρ * M.evidence,meshMass_pos M hr⟩
  let a := v.val^((1:ℝ)/2-peakExponent M)
  let b := v.val^peakExponent M / (peakExponent M + 1)
  let c := meshPeakCoefficient M x
  let P := rankLaw M v
  let Q := (meshEndpointLaw M x hr : Measure ℝ)
  have hp : MemLp id 2 P := large_rank_memLp M hdim v
  obtain ⟨hv,hg⟩ := large_noise_scale M v.val s
  obtain ⟨_,hm,hs⟩ := meshEndpointLaw_moments M x hr hdim
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change charFun (Q.map (a * ·)) s =
      charFun (P.map (fun y => a * (y - b))) (s*c) *
        (Real.exp (-(s^2/2)*largeNoiseVariance M) : ℂ)
    rw [charFun_map_mul,large_charFun_shift,← hg,mul_assoc]
    exact meshTimeLaw_charFun M x ρ (meshRankLaw M (meshMass_pos M hr)
      (peakExponent_pos M)) (a*s)
  · change (∫ y, a * id y ∂Q) = c * (∫ y, a * (id y - b) ∂P)
    change (∫ y, id y ∂Q) = c * ((∫ y, id y ∂P) - b) at hm
    rw [integral_const_mul,integral_const_mul,hm,integral_sub (hp.integrable one_le_two)
      (integrable_const b),integral_const,probReal_univ,one_smul]
    ring
  · change variance (fun y => a * id y) Q =
      c^2 * variance (fun y => a * (id y - b)) P + largeNoiseVariance M
    change variance id Q = c^2 * variance id P +
      if (d:ℝ) = 4*M.b then lateVariance M / M.evidence^2 else 0 at hs
    rw [variance_const_mul,variance_const_mul,variance_sub_const hp.aestronglyMeasurable,
      hs,mul_add,← hv]
    unfold a
    ring

end ParticleReview.Shrinking.TimeClosure
