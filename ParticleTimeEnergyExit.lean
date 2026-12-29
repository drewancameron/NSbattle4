module

public import ParticleTimeEnergyReset
import RecordTies
import CutoffDynamics
import CopyMultiplicity

/-! # The first exit from exact agreement

On the full row event for the recorded sites, any birth leaving a
constant cloud is a strict likelihood record. If the cloud stays fixed
for the entire holding interval, the deletion weights alone force the hit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

def energyFlat (n J k : ℕ) (A : Set (Noise M.toSamplerData n)) : Set (Noise M.toSamplerData n) :=
  A ∩ {ω | ∀ t ≤ k, ∀ i, live M.toSamplerData n ω (J+t) i = live M.toSamplerData n ω J 0}

theorem energyFlat_measurable (n J k : ℕ) {A : Set (Noise M.toSamplerData n)}
    (hA : MeasurableSet[completedFiltration M.toSamplerData n J] A) :
    MeasurableSet[completedFiltration M.toSamplerData n (J+k)] (energyFlat M n J k A) := by
  let D := M.toSamplerData
  have hF := (completedFiltration D n).mono (Nat.le_add_right J k)
  refine (hF _ hA).inter ?_
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun t => MeasurableSet.iInter fun ht =>
    MeasurableSet.iInter fun i => ?_
  exact measurableSet_eq_fun ((measurable_pi_apply i).comp
    ((Rare.live_completed D n (J+t)).mono ((completedFiltration D n).mono (Nat.add_le_add_left ht J)) le_rfl))
    ((measurable_pi_apply 0).comp ((Rare.live_completed D n J).mono hF le_rfl))

theorem energyFlat_anti (n J : ℕ) (A : Set (Noise M.toSamplerData n)) {k l : ℕ} (hkl : k ≤ l) :
    energyFlat M n J l A ⊆ energyFlat M n J k A :=
  fun _ h => ⟨h.1,fun t ht => h.2 t (ht.trans hkl)⟩

theorem energyFlat_max (E : Point d → ℝ) {n J k : ℕ} {A : Set (Noise M.toSamplerData n)}
    {ω : Noise M.toSamplerData n} (h : ω ∈ energyFlat M n J k A) :
    timeEnergyMax M E n ω (J+k) = timeEnergyMax M E n ω J := by
  rw [timeEnergyMax_eq_of_reset M E n ω (J+k) (h.2 k le_rfl),
    timeEnergyMax_eq_of_reset M E n ω J (h.2 0 (Nat.zero_le k))]

/-- The first time the cloud changes after agreement, the incoming
point exceeds every current label in likelihood, almost surely. -/
theorem energyFlat_exit (n J k : ℕ) (A : Set (Noise M.toSamplerData n)) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ω ∈ energyFlat M n J k A →
      ω ∉ energyFlat M n J (k+1) A →
      highest M n ω (J+k) < M.likelihood (birth M.toSamplerData n ω (J+k+1)) := by
  filter_upwards [ae_injOn_mass_recordedSites M n] with ω hinj
  intro h hnot
  let D := M.toSamplerData
  let l := J+k
  let X := live D n ω l
  let y := birth D n ω (l+1)
  let v := victim D X (ω.2 l).1
  have he (i) : X i = X v := (h.2 k le_rfl i).trans (h.2 k le_rfl v).symm
  have hu : highest M n ω l ≤ M.likelihood (X v) :=
    Finset.sup'_le _ _ (fun i _ => (congrArg M.likelihood (he i)).le)
  have hl : M.likelihood (X v) ≤ M.likelihood y := likelihood_deleted_le_birth D n ω l
  refine hu.trans_lt (lt_of_le_of_ne hl ?_)
  intro hL
  have hmass : M.mass (X v) = M.mass y := by
    apply le_antisymm <;> apply le_of_not_gt
    · exact fun hh => ((M.likelihood_lt_iff_mass_lt _ _).mpr hh).ne hL
    · exact fun hh => ((M.likelihood_lt_iff_mass_lt _ _).mpr hh).ne hL.symm
  have hy : X v = y := by
    refine hinj (l+1) ?_ ?_ hmass
    · rw [recordedSites_succ]
      exact mem_insert_of_mem _ (live_mem_recordedSites D n ω l v)
    · rw [recordedSites_succ]
      exact mem_insert _ _
  apply hnot
  refine ⟨h.1,?_⟩
  intro t ht i
  rcases Nat.lt_or_eq_of_le ht with ht|rfl
  · exact h.2 t (Nat.le_of_lt_succ ht) i
  change live D n ω (l+1) i = _
  by_cases hv : i = v
  · rw [hv,live,Function.update_self]
    exact hy.symm.trans (h.2 k le_rfl v)
  rw [live,Function.update_of_ne hv]
  exact h.2 k le_rfl i

theorem energy_record_best (n l : ℕ) (ω : Noise M.toSamplerData n)
    (h : highest M n ω l < M.likelihood (birth M.toSamplerData n ω (l+1))) :
    ∃ i, wideBest M n i ω (l+1) ∧
      live M.toSamplerData n ω (l+1) i = birth M.toSamplerData n ω (l+1) := by
  let D := M.toSamplerData
  let v := victim D (live D n ω l) (ω.2 l).1
  have he : live D n ω (l+1) v = birth D n ω (l+1) := by
    rw [live,Function.update_self]
    rfl
  refine ⟨v,le_antisymm (Finset.le_sup' (fun i => M.likelihood (live D n ω (l+1) i)) (Finset.mem_univ v)) (Finset.sup'_le _ _ ?_),he⟩
  intro a _
  by_cases ha : a = v
  · rw [ha]
  rw [he,live,Function.update_of_ne ha]
  exact (Finset.le_sup' (fun i => M.likelihood (live D n ω l i)) (Finset.mem_univ a)).trans h.le

theorem energyFlat_stop (n J : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {A : Set (Noise M.toSamplerData n)} {ω : Noise M.toSamplerData n}
    (h : ω ∈ energyFlat M n J (holdLength n δ) A) :
    stopIndex M.toSamplerData n ω δ ≤ J+holdLength n δ := by
  let D := M.toSamplerData
  let m := holdLength n δ
  let K := J+m
  let H := M.likelihood (live D n ω J 0)
  have hm := holdLength_spec n hδ
  have hJK : J ≤ K := Nat.le_add_right _ _
  have hH : 0 < H := M.likelihood_pos _
  have hcloud (l : ℕ) (hl : J ≤ l) (hu : l ≤ K) (a : Label n) :
      M.likelihood (live M.toSamplerData n ω l a) = H := by
    have he := h.2 (l-J) (by unfold K m at hu; omega) a
    rw [Nat.add_sub_of_le hl] at he
    exact congrArg M.likelihood he
  have hmean : liveMean D n ω K D.likelihood = H := by
    have ht := hcloud K hJK le_rfl
    change (∑ i, M.likelihood (live M.toSamplerData n ω K i)) / ((n:ℝ)+2) = H
    simp only [ht, Finset.sum_const, Finset.card_univ, Label, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    exact mul_div_cancel_left₀ _ (by positivity)
  have hdead : (remainingWeight n J - remainingWeight n K)*H ≤ deadSum D n ω K := by
    have hsum : (∑ i ∈ Finset.Ico J K, eventWeight n (i+1)) =
        remainingWeight n J - remainingWeight n K := by
      rw [Finset.sum_Ico_eq_sub _ hJK, sum_eventWeight, sum_eventWeight]
      ring
    rw [← hsum, Finset.sum_mul]
    have he : (∑ i ∈ Finset.Ico J K, eventWeight n (i+1)*H) =
        ∑ i ∈ Finset.Ico J K, eventWeight n (i+1)*D.likelihood (deleted D n ω (i+1)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      obtain ⟨hi, hi'⟩ := Finset.mem_Ico.mp hi
      have hh : D.likelihood (deleted D n ω (i+1)) = H :=
        hcloud i hi hi'.le (victim D (live D n ω i) (ω.2 i).1)
      rw [hh]
    rw [he, Finset.sum_Ico_eq_sub _ hJK]
    exact sub_le_self _ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (eventWeight_succ_pos n i).le (D.likelihood_nonneg _))
  have he : remainingWeight n K = remainingWeight n J * exp (-(m:ℝ) / population n) := by
    unfold K
    rw [remainingWeight, remainingWeight, ← exp_add, Nat.cast_add, population]
    congr 1
    ring
  change exp (-(m:ℝ) / population n) < δ / (1+δ) at hm
  have hw := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity : 0 < 1+δ)).mp hm)
    (show 0 < remainingWeight n J from exp_pos _)
  have hh : remainingWeight n K < δ * (remainingWeight n J - remainingWeight n K) := by
    rw [he]
    linarith only [hw]
  have hmpos : 0 < m := by
    by_contra! hm0
    rw [Nat.eq_zero_of_le_zero hm0,Nat.cast_zero,neg_zero,zero_div,exp_zero] at hm
    linarith only [(lt_div_iff₀ (by positivity : 0 < 1+δ)).mp hm]
  apply stopIndex_le_of_hit D n ω δ (by unfold m at hmpos; omega)
  change remainingWeight n K * liveMean D n ω K D.likelihood < _
  rw [hmean]
  apply (mul_lt_mul_of_pos_right hh hH).trans_le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hdead hδ.le

end ParticleReview.Shrinking
