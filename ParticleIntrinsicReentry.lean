module

public import ParticleIntrinsicBirth
public import ParticleIntrinsicSampler
public import ParticleIntrinsicRays

/-! # Reentry under the fitted increasing-score sampler

For every physical cloud the rank and its survivor mean are strictly
positive. Their product is the chance of a passing full redraw on one
attempt. On the two rays, clouds far out on the negative ray show that
the resulting reentry probability has no uniform positive lower bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling Filter Topology
namespace ParticleReview.Intrinsic
open Menu

def tailRank (x : ℝ) := 1 / (1 + max 0 x)

theorem measurable_tailRank : Measurable tailRank :=
  measurable_const.div (measurable_const.add (measurable_const.max measurable_id))

theorem tailRank_map : radial.map tailRank = unitDraw := by
  have h := down_map coin
  change (radial.prod coin).map (tailRank ∘ Prod.fst) = _ at h
  rwa [← Measure.map_map measurable_tailRank measurable_fst,measurePreserving_fst.map_eq] at h

private theorem tailRank_mem (x : ℝ) : tailRank x ∈ Icc (0:ℝ) 1 :=
  Ioc_subset_Icc_self (down_mem (x,()))

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {m n : ℕ} {hm : 0 < m} (D : Run ν down hm)

/-- Probability over the uniform parent slot and the fresh block of attempts. -/
def fittedBirth (k : ℕ) (X : Label n → ℝ × Y) (o : OrderCode n) (B : Set Y) :=
  (birthInputs hm n).real (birthSet (z := tailRank) D (increasing ν).fitted k X o B)

theorem fitted_birth_snd (k : ℕ) (X : Label n → ℝ × Y) (o : OrderCode n)
    {B : Set Y} (hB : MeasurableSet B) :
    fittedBirth D k X o B =
      ν.real B + (1 - physicalMean down down X o * down (X (victimRank down X o)))^m *
        (physicalMean down (fun x => B.indicator (fun _ => (1:ℝ)) x.2) X o - ν.real B) := by
  have h := birth_snd D measurable_tailRank tailRank_map tailRank_mem
    (increasing ν).fitted k X o hB
  unfold Chart.fitted at h
  rw [fit_eq _ (increasing ν).range] at h
  exact h

/-- The event need only be absent from the survivors. The deleted label
may itself have been the last representative. -/
theorem fitted_reentry (k : ℕ) (X : Label n → ℝ × Y) (o : OrderCode n)
    {B : Set Y} (hB : MeasurableSet B) (hν : 0 < ν.real B)
    (hmiss : ∀ i : Fin (n+1), (X ((victimRank down X o).succAbove i)).2 ∉ B) :
    fittedBirth D k X o B = ν.real B *
      (1 - (1 - physicalMean down down X o * down (X (victimRank down X o)))^m) ∧
    0 < fittedBirth D k X o B := by
  have hzero : physicalMean down (fun x => B.indicator (fun _ => (1:ℝ)) x.2) X o = 0 := by
    simp only [physicalMean,indicator_of_notMem (hmiss _),Finset.sum_const_zero,zero_div]
  rw [fitted_birth_snd D k X o hB,hzero,zero_sub,mul_neg,← sub_eq_add_neg,
    mul_comm _ (ν.real B),← mul_one_sub]
  refine ⟨rfl,?_⟩
  have hp : 0 < physicalMean down down X o :=
    div_pos (Finset.sum_pos (fun _ _ => (down_mem _).1) Finset.univ_nonempty) (by positivity)
  have hq : physicalMean down down X o ≤ 1 := by
    rw [← fit_eq measurable_down (increasing ν).range k X o]
    exact ((increasing ν).fitted.c n k X o).2.2
  have ha := down_mem (X (victimRank down X o))
  exact mul_pos hν (sub_pos.mpr (pow_lt_one₀
    (sub_nonneg.mpr ((mul_le_of_le_one_left ha.1.le hq).trans ha.2))
    (sub_lt_self _ (mul_pos hp ha.1)) hm.ne'))

variable (R : Run coin down hm)

theorem bright_reentry (k : ℕ) (X : Label n → ℝ × ℝ) (o : OrderCode n)
    (hmiss : ∀ i : Fin (n+1), (X ((victimRank down X o).succAbove i)).2 ≠ 1) :
    fittedBirth R k X o {1} = 1/2 *
      (1 - (1 - physicalMean down down X o * down (X (victimRank down X o)))^m) ∧
    0 < fittedBirth R k X o {1} := by
  rw [← coin_plus]
  exact fitted_reentry R k X o (measurableSet_singleton 1) (by rw [coin_plus]; norm_num) hmiss

/-- Even for fixed population, order and attempt count, reentry can be
arbitrarily rare on clouds supported on the negative ray. -/
theorem bright_reentry_limit (k : ℕ) (o : OrderCode n) :
    Tendsto (fun j : ℕ => fittedBirth R k (fun _ => ((j:ℝ),-1)) o {1}) atTop (𝓝 0) := by
  let X (j : ℕ) := fun _ : Label n => ((j:ℝ),(-1:ℝ))
  let a (j : ℕ) := 1 / ((j:ℝ) + 1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := (((ha.mul ha).const_sub 1).pow m).const_sub 1
  have he (j : ℕ) : fittedBirth R k (X j) o {1} = 1/2 * (1 - (1 - a j * a j)^m) := by
    rw [(bright_reentry R k (X j) o (fun _ => by norm_num [X])).1]
    have hd (i) : down (X j i) = a j := by
      simp [down,position,X,a,add_comm]
    have hv : physicalMean down down (X j) o = a j := by
      simp only [physicalMean,hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      field_simp
    rw [hv,hd (victimRank down (X j) o)]
  change Tendsto (fun j => fittedBirth R k (X j) o {1}) atTop (𝓝 0)
  simp_rw [he]
  simpa only [mul_zero,sub_zero,one_pow,sub_self] using ht.const_mul ((1:ℝ)/2)

/-- Conditional on any selected parent on the two rays, the actual
attempt block returns a point on the rays with probability one. -/
theorem fitted_birth_rays (k : ℕ) (X : Label n → ℝ × ℝ) (o : OrderCode n)
    (i : Fin (n+1)) (hx : X ((victimRank down X o).succAbove i) ∈ rays) :
    ((Measure.pi fun _ : Fin m => (Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
      (fun e => R.mixed.targetEventBirth (increasing coin).fitted k X (o,i,e))) rays = 1 := by
  have h := birth_law R measurable_tailRank (increasing coin).fitted k X o i
  exact (congrArg (fun μ : Measure (ℝ × ℝ) => μ rays) h).trans
    (accepted_rays measurable_tailRank _ _ _ hx)

end ParticleReview.Intrinsic
