module

public import ParticleTimeFreeDefs
import all ParticleTimeWideKernel
import all ParticleTimeWideProposal

/-! # Uniform Gaussian replacement bounds for a growing set of seeds

Any point within unit distance of the reference seed can propose into
the same local likelihood band with probability bounded below. The
bound holds at every attempt, including after a Metropolis rejection.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem free_kernel_translate :
    ∃ a : ℝ, 0 < a ∧ ∀ x s : Point d, ‖s-x‖ ≤ 1 →
      ∀ A : Set (Point d), MeasurableSet A →
        a * M.proposal.real {e | ‖e‖ ≤ 1 ∧ x+e ∈ A} ≤
          M.proposal.real {e | s+e ∈ A} := by
  obtain ⟨a,ha,hs⟩ := holdCDF_translate M
  refine ⟨a,ha,fun x s hxs A hA => ?_⟩
  have hT : (1:ℝ) ≤ M.T := by exact_mod_cast M.T_pos
  have hnorm : ‖x-s‖ ≤ M.T := (norm_sub_rev x s).le.trans (hxs.trans hT)
  refine le_trans ?_ (hs (x-s) hnorm _ (hA.preimage (measurable_const_add s)))
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) ha.le
  rintro e ⟨he,heA⟩
  refine ⟨he,?_⟩
  change s+(x-s+e) ∈ A
  rwa [← add_assoc,add_comm s,sub_add_cancel]

private theorem free_kernel_inside {c : ℝ} (hc : 0 < c) {A : Set (Point d)}
    (hA : MeasurableSet A) (hp : ∀ y ∈ A, c ≤ M.proposal.real {e | y+e ∈ A})
    (s z : Point d) (hs : s ∈ A) :
    c^M.T ≤ replacementTest M (M.mass z) (A.indicator (fun _ => 1)) s := by
  refine wide_guide M s z hA (fun _ => A) (Subset.refl _) hs hc ?_
  exact fun _ y hy => ⟨hy, (hp y hy).trans (measureReal_mono fun _ h => Or.inl h)⟩

/-- One constant works for every seed in the local band, for copying
the reference point once its quantile is reached, and for keeping the
likelihood below the starting level from any seed. -/
theorem time_free_kernel :
    ∃ ε b : ℝ, ε ∈ Ioc (0:ℝ) (1/2) ∧ b ∈ Ioc (0:ℝ) 1 ∧ FreeKernel M ε b := by
  obtain ⟨ε,c,hε,hc,hband⟩ := holdCDF_band M
  obtain ⟨a,ha,ht⟩ := free_kernel_translate M
  let u := min (a*c) ε
  have hu : 0 < u := lt_min (mul_pos ha hc) hε.1
  have hhalf : u ≤ 1/2 := (min_le_right ..).trans hε.2
  refine ⟨ε,u^M.T,hε,⟨pow_pos hu _,pow_le_one₀ hu.le (hhalf.trans (by norm_num))⟩,?_⟩
  intro x z
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  refine ⟨?_,?_,?_⟩
  · have hA : MeasurableSet (freeZone M ε x) :=
      (measurableSet_le (measurable_id.sub measurable_const).norm measurable_const).inter
        ((measurableSet_le hL measurable_const).inter (measurableSet_le measurable_const
          ((holdCDF_measurable M).comp (measurable_const.prodMk hL))))
    intro s hs
    refine free_kernel_inside M hu hA ?_ s z hs
    intro y hy
    refine (min_le_left ..).trans (le_trans ?_ (ht x y hy.1 _ hA))
    refine mul_le_mul_of_nonneg_left ((hband x x (by simp)).trans (measureReal_mono ?_)) ha.le
    rintro e ⟨he,hl,hq⟩
    exact ⟨he,by simpa using he,hl,hq⟩
  · intro hz
    refine wide_guide M x z (measurableSet_singleton x) (fun _ => {x})
      (Subset.refl _) (mem_singleton x) hu ?_
    rintro _ y (rfl : y = x)
    exact ⟨mem_singleton _,(min_le_right ..).trans
      (hz.trans (measureReal_mono fun _ h => Or.inr h))⟩
  · refine free_kernel_inside M hu (measurableSet_le hL measurable_const) ?_ x z le_rfl
    intro y hy
    exact hhalf.trans ((holdCDF_half M y).trans (holdCDF_mono M y hy))

end ParticleReview.Shrinking
