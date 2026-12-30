module

public import ParticleWeightedHistory
public import ParticleWeightedEnergyDef
public import ParticleWeightedInitial
public import ParticleWeightedProduct

/-! # Bounding the completed total up to exit

All deleted marks vanish while the cut stays high. Thus a large completed
total forces a large energy of the post-replacement cloud, also at time
zero. The constants below allow any fixed positive number of attempts. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Intrinsic
open Menu

theorem energy_growth (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    (1 + 2 / ((n:ℝ)+1)) ^ completed n H ≤ Real.exp (4 * H) := by
  have hN : 0 < population n := by unfold population; positivity
  have h : 1 + 2 / ((n:ℝ)+1) ≤ Real.exp (4 / population n) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [add_comm,add_le_add_iff_right,div_le_div_iff₀ (by positivity) hN,population]
    linarith
  refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hN.le hH))
    (show 0 ≤ 4 / population n by positivity)).trans_eq ?_
  field_simp

private theorem root_bound {N w S ε : ℝ} (hN : 0 < N) (hw : w ∈ Icc (0:ℝ) 1)
    (hε : 0 < ε) (h : ε ≤ |Real.sqrt N * (w * (S/N))|) : N * ε^2 ≤ S^2 := by
  have h1 := pow_le_pow_left₀ hε.le h 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hN.le,mul_pow,div_pow] at h1
  have h2 : N * ε^2 ≤ w^2 * S^2 := by
    field_simp at h1
    linarith
  exact h2.trans (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hw.1 hw.2))

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {m n : ℕ} {hm : 0 < m} (D : Run ν down hm) (C : Selector (ℝ × Y) Mix.Weight)
    {f : ℝ → ℝ} {g : Y → ℝ} {c d ε : ℝ}

omit [IsProbabilityMeasure ν] in
theorem total_energy (hs : ∀ t, c ≤ tailRank t → f t = 0) (hd : 0 ≤ d) (hε : 0 < ε)
    (ζ : TargetNoise (Plateau.witness m hm) (ℝ × Y) n) (k : ℕ)
    (hk : ∀ j < k, aboveFloor c (D.mixed.targetLive C n ζ j)) :
    let F := fun x : ℝ × Y => f x.1 * g x.2
    ε ≤ |Real.sqrt (population n) * D.mixed.targetTotal C n ζ k F| →
    population n * ε^2 ≤ tailEnergy F d (D.mixed.targetLive C n ζ k) := by
  intro F h
  have hz : D.mixed.targetDeadSum C n ζ k F = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hv : c ≤ tailRank (D.mixed.targetDeleted C n ζ (j+1)).1 :=
      hk j (Finset.mem_range.mp hj) (ζ.2 j).1
    rw [show F (D.mixed.targetDeleted C n ζ (j+1)) = 0 from
      mul_eq_zero_of_left (hs _ hv) _, mul_zero]
  rw [Lift.targetTotal,hz,zero_add,Lift.targetLiveMean_eq_population] at h
  have hN : 0 < population n := by unfold population; positivity
  have hw : remainingWeight n k ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hN.le)⟩
  exact (root_bound hN hw hε h).trans ((le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (le_add_of_nonneg_right (mul_nonneg hN.le hd)))

theorem energy_start (ν : Measure Y) [IsProbabilityMeasure ν]
    (hf : Measurable f) (hi : Integrable f radial) (h0 : (∫ t, f t ∂radial) = 0)
    (h2 : Integrable (fun t => f t ^ 2) radial)
    (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1) (m n : ℕ) :
    let I := ∫ t, f t ^ 2 ∂radial
    let F := fun x : ℝ × Y => f x.1 * g x.2
    let P := Measure.pi fun _ : Label n => prior ν
    let E := fun X : Label n → ℝ × Y => tailEnergy F (m * I) X
    Measurable E ∧ Integrable E P ∧ (∫ X, E X ∂P) ≤ population n * (2 + m) * I := by
  intro I F P E
  obtain ⟨hm',hi',hz,hs,hb⟩ := tail_product ν hf hi h0 h2 hg bg
  obtain ⟨hG,hmean⟩ := initial_energy hm' hi' hz hs n
  have hmF : Measurable F := hm'
  refine ⟨?_,hG.add (integrable_const _),?_⟩
  · unfold E tailEnergy
    fun_prop
  · unfold E tailEnergy
    rw [integral_add hG (integrable_const _),hmean,integral_const,probReal_univ,one_smul]
    have hn : 0 ≤ population n := by unfold population; positivity
    unfold I
    nlinarith [mul_le_mul_of_nonneg_left hb hn]

end ParticleReview.Intrinsic
