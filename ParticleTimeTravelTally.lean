module

public import ParticleTimeTravelBirth
public import ParticleTimeTravelCountRate
public import ParticleTimeTravelKernelGrowth
import ParticleTimeTravelCountPoint
import KernelComparison

/-! # Live counts for random upper sets

A nonfull count loses no member on deletion. Every member then
contributes a distinct term in the replacement average.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n : ℕ}

variable (B : Noise M.toSamplerData n → Set (Point d))

def timeTravelTally (j : ℕ) (ω : Noise M.toSamplerData n) : ℕ :=
  ∑ i : Label n, (B ω).indicator (fun _ => 1) (live M.toSamplerData n ω j i)

theorem measurable_timeTravelTally {j : ℕ}
    (hB : MeasurableSet[(completedFiltration M.toSamplerData n j).prod inferInstance]
      {p : Noise M.toSamplerData n × Point d | p.2 ∈ B p.1}) :
    Measurable[completedFiltration M.toSamplerData n j] (timeTravelTally M B j) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := completedFiltration M.toSamplerData n j
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have hL : Measurable (fun ω => live M.toSamplerData n ω j i) :=
    (measurable_pi_apply i).comp (Rare.live_completed M.toSamplerData n j)
  exact (measurable_const.indicator hB).comp (measurable_id.prodMk hL)

theorem timeTravelTally_lt {j : ℕ} {ω : Noise M.toSamplerData n} :
    timeTravelTally M B j ω < n+2 ↔ ∃ i, live M.toSamplerData n ω j i ∉ B ω := by
  let X := live M.toSamplerData n ω j
  have he : (∑ _ : Label n, (1:ℕ)) = n+2 := by simp [Label]
  constructor
  · intro h
    by_contra! hh
    apply h.ne
    exact (Finset.sum_congr rfl (fun i _ => indicator_of_mem (hh i) _)).trans he
  · rintro ⟨i,hi⟩
    rw [← he]
    apply Finset.sum_lt_sum
    · intro a _
      exact indicator_le_self' (fun _ _ => Nat.zero_le 1) _
    · exact ⟨i,Finset.mem_univ i,by rw [indicator_of_notMem hi]; exact Nat.zero_lt_one⟩

theorem timeTravelTally_step {j : ℕ} {ω : Noise M.toSamplerData n}
    (hu : ∀ x ∈ B ω, ∀ y, M.likelihood x ≤ M.likelihood y → y ∈ B ω)
    (hlt : timeTravelTally M B j ω < n+2) :
    let X := live M.toSamplerData n ω j
    let v := victim M.toSamplerData X (ω.2 j).1
    X v ∉ B ω ∧ timeTravelTally M B (j+1) ω = timeTravelTally M B j ω +
      (B ω).indicator (fun _ => 1) (birth M.toSamplerData n ω (j+1)) := by
  intro X v
  obtain ⟨i,hi⟩ := (timeTravelTally_lt M B).mp hlt
  have hv : X v ∉ B ω := fun h => hi (hu _ h _ (victim_min M.toSamplerData X (ω.2 j).1 i))
  refine ⟨hv,?_⟩
  let f := (B ω).indicator (fun _ => (1:ℕ))
  change (∑ i : Label n, f (live M.toSamplerData n ω (j+1) i)) = (∑ i : Label n, f (X i)) + _
  rw [Fin.sum_univ_succAbove _ v,Fin.sum_univ_succAbove (fun i => f (X i)) v,
    show f (X v) = 0 from indicator_of_notMem hv _,zero_add,add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [live,Function.update_of_ne (Fin.succAbove_ne v a)]
  · unfold v X
    rw [live,Function.update_self]
    rfl

theorem timeTravelTally_sum {j : ℕ} {ω : Noise M.toSamplerData n} {r : ℝ}
    (hu : ∀ x ∈ B ω, ∀ y, M.likelihood x ≤ M.likelihood y → y ∈ B ω)
    (hlt : timeTravelTally M B j ω < n+2)
    (hb : ∀ i, live M.toSamplerData n ω j i ∈ B ω →
      let X := live M.toSamplerData n ω j
      let v := victim M.toSamplerData X (ω.2 j).1
      r ≤ replacementTest M (M.mass (X v)) ((B ω).indicator (fun _ => 1)) (X i)) :
    r * timeTravelTally M B j ω ≤ timeBirthSum M j ω (B ω) := by
  let X := live M.toSamplerData n ω j
  let v := victim M.toSamplerData X (ω.2 j).1
  let f := (B ω).indicator (fun _ => (1:ℕ))
  let g := (B ω).indicator (fun _ => (1:ℝ))
  have hn (k : ℕ) : 0 ≤ (attemptTest M (M.mass (X v)))^[k] g := by
    induction k with
    | zero => exact fun x => indicator_nonneg (fun _ _ => zero_le_one) x
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact attemptTest_nonneg M _ ih
  have hv : X v ∉ B ω := (timeTravelTally_step M B hu hlt).1
  change r * ((∑ i : Label n, f (X i) : ℕ) : ℝ) ≤ _
  rw [Fin.sum_univ_succAbove _ v,show f (X v) = 0 from indicator_of_notMem hv _,zero_add,
    Nat.cast_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : X (v.succAbove a) ∈ B ω
  · rw [show f (X (v.succAbove a)) = 1 from indicator_of_mem ha _,Nat.cast_one,mul_one]
    exact hb _ ha
  · rw [show f (X (v.succAbove a)) = 0 from indicator_of_notMem ha _,Nat.cast_zero,mul_zero]
    exact hn M.T _

end ParticleReview.Shrinking
