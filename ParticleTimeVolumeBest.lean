module

public import ParticleTimeVolumeGauge
public import ParticleTimeFreeDefs
import CutoffDynamics

/-! # The smallest strict superlevel volume in the live cloud

Higher likelihood means smaller volume. The minimum volume cannot
increase because the newborn always meets the deleted likelihood.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

def bestVolume (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => timeVolume M (live M.toSamplerData n ω j i))

theorem bestVolume_nonneg (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    0 ≤ bestVolume M n ω j :=
  Finset.le_inf' _ _ (fun _ _ => timeVolume_nonneg M _)

theorem bestVolume_le (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) (i : Label n) :
    bestVolume M n ω j ≤ timeVolume M (live M.toSamplerData n ω j i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem bestVolume_eq (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) (i : Label n)
    (hi : wideBest M n i ω j) :
    bestVolume M n ω j = timeVolume M (live M.toSamplerData n ω j i) := by
  refine le_antisymm (bestVolume_le M n ω j i) (Finset.le_inf' _ _ ?_)
  intro a _
  apply timeVolume_anti M
  exact (Finset.le_sup' (fun b => M.likelihood (live M.toSamplerData n ω j b))
    (Finset.mem_univ a)).trans_eq (Eq.symm hi)

theorem bestVolume_le_birth (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    bestVolume M n ω (j+1) ≤ timeVolume M (birth M.toSamplerData n ω (j+1)) := by
  let D := M.toSamplerData
  have h := bestVolume_le M n ω (j+1) (victim D (live D n ω j) (ω.2 j).1)
  rw [live,Function.update_self] at h
  exact h

theorem bestVolume_anti (n : ℕ) (ω : Noise M.toSamplerData n) :
    Antitone (bestVolume M n ω) := by
  apply antitone_nat_of_succ_le
  intro j
  refine Finset.le_inf' _ _ ?_
  intro i _
  refine (bestVolume_le M n ω (j+1) i).trans (timeVolume_anti M ?_)
  let D := M.toSamplerData
  let v := victim D (live D n ω j) (ω.2 j).1
  by_cases h : i = v
  · rw [h,live,Function.update_self]
    exact likelihood_deleted_le_birth D n ω j
  rw [live,Function.update_of_ne h]

theorem measurable_bestVolume (n j : ℕ) :
    Measurable[completedFiltration M.toSamplerData n j] (fun ω => bestVolume M n ω j) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := completedFiltration M.toSamplerData n j
  have hm (a : Label n) : Measurable (fun ω => timeVolume M (live M.toSamplerData n ω j a)) :=
    (measurable_timeVolume M).comp ((measurable_pi_apply a).comp (Rare.live_completed M.toSamplerData n j))
  exact (Continuous.finset_inf'_apply (s := Finset.univ) Finset.univ_nonempty
    (fun (a : Label n) _ => continuous_apply (A := fun _ : Label n => ℝ) a)).measurable.comp
      (Measurable.of_eval hm)

end ParticleReview.Shrinking
