module

public import ParticleTimeUniformTail

/-! # The mesh cube approximation on compact sets of positive masses

A single cube law at each refinement level works for every positive mass.
Monotonicity of the clipped logarithmic formula brackets all nearby masses
on that same cube. Weak continuity of the limiting rank law and atomlessness
make the brackets uniform over all real thresholds.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ}

/-- Increasing the mass increases the grid value weakly. Below the clipping
point of the smaller mass, even a zero coordinate contributes zero there. -/
theorem cube_grid_mono (p : ℝ) {w : ℝ} (hw : 0 ≤ w) (m : ℕ)
    (z : Fin m → Icc (0:ℝ) 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    meshCubeGrid p w m a z ≤ meshCubeGrid p w m b z := by
  unfold meshCubeGrid
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hw
  rcases le_total (z i).val (Real.exp (-a)) with h | h
  · rw [max_eq_left h, Real.log_exp, neg_neg, div_self ha.ne', min_self]
    exact min_le_left _ _
  · have hb := (Real.exp_le_exp.mpr (neg_le_neg hab)).trans h
    rw [max_eq_right h,max_eq_right hb]
    exact min_le_min le_rfl (div_le_div_of_nonneg_left (neg_nonneg.mpr
      (Real.log_nonpos (z i).property.1 (z i).property.2)) ha hab)

/-- The cube laws with the prescribed moments approximate the rank tails
uniformly on any compact set of positive masses and over the entire line. -/
theorem cube_tails (M : Model d) (x : Point d) : CubeTails M x := by
  intro hx hdim ν hν K hK ε he
  let G (j : ℕ) (u : Ioi (0:ℝ)) := meshCubeGrid (peakExponent M) (meshWidth j) (meshSize j) u.val
  let B (j : ℕ) (u : Ioi (0:ℝ)) (y : ℝ) := (ν j : Measure _).real {w | y < G j u w}
  let S (u : Ioi (0:ℝ)) (y : ℝ) := (rankLaw M u).real (Ioi y)
  have hmono (j : ℕ) (y : ℝ) : Monotone fun u => B j u y := by
    intro a b hab
    exact measureReal_mono fun w hw =>
      lt_of_lt_of_le hw (cube_grid_mono _ (meshWidth_pos j).le _ w a.property hab)
  have hna (u : Ioi (0:ℝ)) : NullSingletonClass (rankLaw M u) :=
    meshRankLaw_atomless M u.property (peakExponent_pos M) (timeFit_power_le M hdim)
  have hε : 0 < ε / 3 := by positivity
  have hfixed (u : Ioi (0:ℝ)) : ∀ᶠ j in atTop, ∀ y, |B j u y - S u y| < ε / 3 := by
    have hl := meshCubeGrid_weak M hx u.property (peakExponent_pos M) hν
    filter_upwards [uniform_tail_weak hl (hna u) _ hε] with j hj y
    have h := hj y
    change |((ν j : Measure _).map (G j u)).real (Ioi y) - S u y| < ε / 3 at h
    have hm : Measurable (G j u) := (meshCubeGrid_continuous ..).measurable
    rw [Measure.real,Measure.map_apply hm measurableSet_Ioi] at h
    exact h
  change ∀ᶠ j in atTop, ∀ u ∈ K, ∀ y, |B j u y - S u y| < ε
  refine eventually_on_compact hK fun u _ => ?_
  have hc : ∀ᶠ v in 𝓝 u, ∀ y, |S v y - S u y| < ε / 3 :=
    uniform_tail_weak ((meshRankLaw_continuous M (peakExponent_pos M)).tendsto u) (hna u) _ hε
  obtain ⟨a,b,⟨ha,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hc
  obtain ⟨l,hal,hlu⟩ := exists_between ha
  obtain ⟨r,hur,hrb⟩ := exists_between hb
  refine ⟨Ioo l r, Ioo_mem_nhds hlu hur, ?_⟩
  filter_upwards [hfixed l,hfixed r] with j hl hr v hv y
  have hnear (w : Ioi (0:ℝ)) (hw : w ∈ Ioo a b) : |S w y - S u y| < ε / 3 := hsub hw y
  have h₁ := hnear l ⟨hal,hlu.trans hb⟩
  have h₂ := hnear r ⟨ha.trans hur,hrb⟩
  have h₃ := hnear v ⟨hal.trans hv.1,hv.2.trans hrb⟩
  have h₄ := hl y
  have h₅ := hr y
  rw [abs_lt] at h₁ h₂ h₃ h₄ h₅ ⊢
  exact ⟨by linarith only [h₁.1,h₃.2,h₄.1,hmono j y hv.1.le],
    by linarith only [h₂.2,h₃.1,h₅.2,hmono j y hv.2.le]⟩

end ParticleReview.Shrinking.TimeClosure
