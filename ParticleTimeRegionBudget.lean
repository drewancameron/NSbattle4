module

public import ParticleTimeRegionGauge
public import ParticleTimeFreeDefs
import CutoffDynamics
import CopyMultiplicity

/-! # Volume within a region and strict records outside it

A birth outside the chosen set is charged only if its likelihood strictly
exceeds every live likelihood just before the deletion. Each such record
costs one unit. Inside the set, the available volume is bounded by the
Lebesgue measure of the set itself.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

def regionBest (S : Set (Point d)) (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i => timeRegionVolume M S (live M.toSamplerData n ω j i))

open scoped Classical in
/-- Number of strict record births outside the region through completed event j. -/
def regionRecords (S : Set (Point d)) (n : ℕ) (ω : Noise M.toSamplerData n) : ℕ → ℝ
  | 0 => 0
  | j+1 => regionRecords S n ω j +
    if highest M n ω j < M.likelihood (birth M.toSamplerData n ω (j+1)) ∧
        birth M.toSamplerData n ω (j+1) ∉ S then 1 else 0

def regionBudget (S : Set (Point d)) (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) : ℝ :=
  regionBest M S n ω j - regionRecords M S n ω j

theorem regionBudget_lower (S : Set (Point d)) (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    -regionRecords M S n ω j ≤ regionBudget M S n ω j := by
  have hn : 0 ≤ regionBest M S n ω j :=
    Finset.le_inf' _ _ (fun _ _ => timeRegionVolume_nonneg M S _)
  unfold regionBudget
  linarith only [hn]

theorem regionRecords_mono (S : Set (Point d)) (n : ℕ) (ω : Noise M.toSamplerData n) :
    Monotone (regionRecords M S n ω) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [regionRecords]
  apply le_add_of_nonneg_right
  split <;> norm_num

variable {S : Set (Point d)}

private theorem regionBest_le (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) (i : Label n) :
    regionBest M S n ω j ≤ timeRegionVolume M S (live M.toSamplerData n ω j i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem regionBudget_le (hfin : volume S ≠ ⊤) (n : ℕ) (ω : Noise M.toSamplerData n) :
    regionBudget M S n ω 0 ≤ volume.real S := by
  rw [regionBudget,regionRecords,sub_zero]
  exact (regionBest_le M n ω 0 0).trans (timeRegionVolume_le M hfin _)

private theorem regionBest_eq (hfin : volume S ≠ ⊤) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) (i : Label n) (hi : wideBest M n i ω j) :
    regionBest M S n ω j = timeRegionVolume M S (live M.toSamplerData n ω j i) := by
  refine le_antisymm (regionBest_le M n ω j i) (Finset.le_inf' _ _ ?_)
  intro a _
  apply timeRegionVolume_anti M hfin
  exact (Finset.le_sup' (fun b => M.likelihood (live M.toSamplerData n ω j b))
    (Finset.mem_univ a)).trans_eq (Eq.symm hi)

private theorem regionBest_le_birth (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    regionBest M S n ω (j+1) ≤ timeRegionVolume M S (birth M.toSamplerData n ω (j+1)) := by
  let D := M.toSamplerData
  have h := regionBest_le (S := S) M n ω (j+1) (victim D (live D n ω j) (ω.2 j).1)
  rw [live,Function.update_self] at h
  exact h

private theorem regionBest_anti (hfin : volume S ≠ ⊤) (n : ℕ) (ω : Noise M.toSamplerData n) :
    Antitone (regionBest M S n ω) := by
  apply antitone_nat_of_succ_le
  intro j
  refine Finset.le_inf' _ _ ?_
  intro i _
  refine (regionBest_le M n ω (j+1) i).trans (timeRegionVolume_anti M hfin ?_)
  let D := M.toSamplerData
  let v := victim D (live D n ω j) (ω.2 j).1
  by_cases h : i = v
  · rw [h,live,Function.update_self]
    exact likelihood_deleted_le_birth D n ω j
  rw [live,Function.update_of_ne h]

theorem regionBudget_anti (hfin : volume S ≠ ⊤) (n : ℕ) (ω : Noise M.toSamplerData n) :
    Antitone (regionBudget M S n ω) :=
  fun _ _ h => sub_le_sub (regionBest_anti M hfin n ω h) (regionRecords_mono M S n ω h)

theorem regionBudget_drop (hfin : volume S ≠ ⊤) (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ)
    (i : Label n) (hi : wideBest M n i ω j) {u : ℝ} (hu : u ≤ 1)
    (hy : M.likelihood (live M.toSamplerData n ω j i) <
      M.likelihood (birth M.toSamplerData n ω (j+1)))
    (hd : birth M.toSamplerData n ω (j+1) ∉ S ∨
      timeRegionVolume M S (birth M.toSamplerData n ω (j+1)) ≤
        timeRegionVolume M S (live M.toSamplerData n ω j i) - u) :
    regionBudget M S n ω (j+1) ≤ regionBudget M S n ω j - u := by
  unfold regionBudget
  rcases hd with hs|hv
  · have h : highest M n ω j < M.likelihood (birth M.toSamplerData n ω (j+1)) :=
      (Eq.symm hi).trans_lt hy
    rw [regionRecords,ite_eq_left (And.intro h hs)]
    linarith only [hu,regionBest_anti M hfin n ω (Nat.le_succ j)]
  · rw [← regionBest_eq M hfin n ω j i hi] at hv
    linarith only [(regionBest_le_birth M n ω j).trans hv, regionRecords_mono M S n ω (Nat.le_succ j)]

private theorem measurable_regionBest (hS : MeasurableSet S) (n j : ℕ) :
    Measurable[completedFiltration M.toSamplerData n j] (fun ω => regionBest M S n ω j) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := completedFiltration M.toSamplerData n j
  have hm (a : Label n) : Measurable (fun ω => timeRegionVolume M S (live M.toSamplerData n ω j a)) :=
    (measurable_timeRegionVolume M hS).comp
      ((measurable_pi_apply a).comp (Rare.live_completed M.toSamplerData n j))
  exact (Continuous.finset_inf'_apply (s := Finset.univ) Finset.univ_nonempty
    (fun (a : Label n) _ => continuous_apply (A := fun _ : Label n => ℝ) a)).measurable.comp
      (Measurable.of_eval hm)

theorem measurable_regionRecords (hS : MeasurableSet S) (n j : ℕ) :
    Measurable[completedFiltration M.toSamplerData n j] (fun ω => regionRecords M S n ω j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    let D := M.toSamplerData
    let : MeasurableSpace (Noise D n) := completedFiltration D n (j+1)
    have hL : Measurable M.likelihood := D.likelihood_measurable
    have hm (a : Label n) : Measurable (fun ω => M.likelihood (live D n ω j a)) :=
      hL.comp ((measurable_pi_apply a).comp
        ((Rare.live_completed D n j).mono ((completedFiltration D n).mono (Nat.le_succ j)) le_rfl))
    have hh : Measurable (fun ω => highest M n ω j) :=
      (Continuous.finset_sup'_apply (s := Finset.univ) Finset.univ_nonempty
        (fun (a : Label n) _ => continuous_apply (A := fun _ : Label n => ℝ) a)).measurable.comp
          (Measurable.of_eval hm)
    have hb := measurable_birth_at_completion D n j
    simp only [regionRecords]
    exact (ih.mono ((completedFiltration D n).mono (Nat.le_succ j)) le_rfl).add
      (Measurable.ite ((measurableSet_lt hh (hL.comp hb)).inter (hb hS).compl)
        measurable_const measurable_const)

theorem measurable_regionBudget (hS : MeasurableSet S) (n j : ℕ) :
    Measurable[completedFiltration M.toSamplerData n j] (fun ω => regionBudget M S n ω j) :=
  (measurable_regionBest M hS n j).sub (measurable_regionRecords M hS n j)

end ParticleReview.Shrinking
