module

public import ParticleTimeEnergyStep

/-! # A uniform chance of stopping or lowering the largest live energy

Reset to a maximizing location. At low energy this already supplies
the decrease. Otherwise follow the constant cloud to its first exit or
the end of the holding interval. A second reset at a sufficiently low
record gives the decrease. Summing over disjoint first exits preserves
a probability of order at least exp(−D N), uniformly in the tolerance
under the stated bound on exceptional records.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {E : Point d → ℝ} {D δ R w q : ℝ}

private theorem energy_high_block (hD : 0 < D) (hr : EnergyReset M D) (hE : Measurable E)
    (n j J K : ℕ) (hj : j ≤ J) (hδ : 0 < δ) (hk : J+holdLength n δ+(n+2+(n+2)) ≤ K)
    (hq : 0 ≤ q) (hm : (holdLength n δ:ℝ)*q ≤ 1/2) (hb : EnergyBad M E n R w q)
    (A : Set (Noise M.toSamplerData n)) (hA : MeasurableSet[completedFiltration M.toSamplerData n J] A)
    (he : ∀ ω ∈ A, R ≤ timeEnergyMax M E n ω J ∧
      timeEnergyMax M E n ω J ≤ timeEnergyMax M E n ω j)
    (ht : ∀ ω ∈ A, ∀ a, live M.toSamplerData n ω J a = live M.toSamplerData n ω J 0) :
    exp (-D*population n) * (runLaw M.toSamplerData n).real A / 2 ≤
      (runLaw M.toSamplerData n).real (energyGain M E n δ w j K ∩ A) := by
  let G := energyGain M E n δ w j K
  let μ := runLaw M.toSamplerData n
  let p := exp (-D*population n)
  let C (k : ℕ) := energyFlat M n J k A
  have hstart : C 0 = A := by
    refine inter_eq_self_of_subset_left (fun ω h t h' => ?_)
    rw [Nat.eq_zero_of_le_zero h',Nat.add_zero]
    exact ht ω h
  have h (k : ℕ) (hle : k ≤ holdLength n δ) :
      p * μ.real A + μ.real (G ∩ C k) ≤
        μ.real (G ∩ A) + p * μ.real (C k) + k * (p*q*μ.real A) := by
    induction k with
    | zero => rw [hstart,Nat.cast_zero,zero_mul,add_zero,add_comm]
    | succ k ih =>
      have hs := energy_exit_step M (δ := δ) hr hE n j J k K hj (by omega) hq hb A hA he
      change p * μ.real (C k) + μ.real (G ∩ C (k+1)) ≤
        μ.real (G ∩ C k) + p * μ.real (C (k+1)) + p*q*μ.real A at hs
      rw [Nat.cast_succ]
      linarith only [hs,ih (by omega)]
  have hlast : C (holdLength n δ) ⊆ G := fun ω hω =>
    Or.inl ((energyFlat_stop M n J hδ hω).trans (by omega))
  have hf := h (holdLength n δ) le_rfl
  rw [inter_eq_self_of_subset_right hlast] at hf
  have hp : p ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hD.le) (by unfold population; positivity))
  have hu := mul_le_of_le_one_left (measureReal_nonneg (μ := μ) (s := C (holdLength n δ))) hp
  have hv := mul_le_mul_of_nonneg_right hm
    (mul_nonneg (show 0 ≤ p from (exp_pos _).le) (measureReal_nonneg (μ := μ) (s := A)))
  change p * μ.real A / 2 ≤ μ.real (G ∩ A)
  linarith only [hf,hu,hv]

/-- The conditional estimate holds on any completed surviving prefix
of sufficiently high energy. The energy decrease is attained at some
completed event in the block and need not persist until its endpoint. -/
theorem time_energy_block :
    ∃ D : ℝ, 0 < D ∧ ∀ (E : Point d → ℝ), Measurable E → ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ (R w q : ℝ), 0 < w → 0 ≤ q → (holdLength n δ:ℝ)*q ≤ 1/2 →
      EnergyBad M E n R w q →
      ∀ (j : ℕ) (A : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n j] A →
      (∀ ω ∈ A, j < stopIndex M.toSamplerData n ω δ ∧ R+w ≤ timeEnergyMax M E n ω j) →
      let l := n+2+(n+2)+holdLength n δ+(n+2+(n+2))+1
      exp (-D*population n) * (runLaw M.toSamplerData n).real A ≤
        (runLaw M.toSamplerData n).real (A ∩ {ω | stopIndex M.toSamplerData n ω δ ≤ j+l ∨
          ∃ k, j ≤ k ∧ k ≤ j+l ∧ timeEnergyMax M E n ω k ≤ timeEnergyMax M E n ω j - w}) := by
  obtain ⟨D,hD,hr⟩ := time_energy_reset M
  refine ⟨D+D,by positivity,?_⟩
  intro E hE n δ hδ R w q _hw hq hm hb j A hA hs l
  let J := j+(n+2+(n+2))
  let K := j+l
  let G := energyGain M E n δ w j K
  let μ := runLaw M.toSamplerData n
  let p := exp (-D*population n)
  have hp : 0 ≤ p := (exp_pos _).le
  have hp' : p ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hD.le) (by unfold population; positivity))
  have hj : j ≤ J := Nat.le_add_right ..
  have hk : J+holdLength n δ+(n+2+(n+2)) ≤ K := by unfold K l J; omega
  have hh (ω) (_ : ω ∈ A) : ∃ i, wideBest M n i ω j ∧ ω ∈ (univ : Set (Noise M.toSamplerData n)) := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => M.likelihood (live M.toSamplerData n ω j i))
    exact ⟨i,hi.symm,mem_univ _⟩
  obtain ⟨i,B,hB,hprob,hsite⟩ := hr n j A (fun _ => univ) hA (fun _ => MeasurableSet.univ) hh
  let U := B ∩ {ω | R ≤ timeEnergyMax M E n ω J}
  let V := B \ U
  have hU : MeasurableSet[completedFiltration M.toSamplerData n J] U :=
    hB.inter (measurableSet_le measurable_const (measurable_timeEnergyMax M hE n J))
  have hmV : MeasurableSet V :=
    (completedFiltration M.toSamplerData n).le J _ (hB.diff hU)
  have hmax (ω) (hω : ω ∈ U) :
      R ≤ timeEnergyMax M E n ω J ∧ timeEnergyMax M E n ω J ≤ timeEnergyMax M E n ω j :=
    ⟨hω.2,(timeEnergyMax_eq_of_reset M E n ω J (hsite ω hω.1).2.2).le.trans
      (le_timeEnergyMax M E n ω j i)⟩
  have hflat (ω) (hω : ω ∈ U) (a : Label n) :
      live M.toSamplerData n ω J a = live M.toSamplerData n ω J 0 :=
    ((hsite ω hω.1).2.2 a).trans ((hsite ω hω.1).2.2 0).symm
  have hgain : p * μ.real U / 2 ≤ μ.real (G ∩ U) :=
    energy_high_block M hD hr hE n j J K hj hδ hk hq hm hb U hU hmax hflat
  have hsub : (G ∩ U) ∪ V ⊆ A ∩ G := by
    rintro ω (h|h)
    · exact ⟨(hsite ω h.2.1).1,h.1⟩
    have ha := (hsite ω h.1).1
    refine ⟨ha,Or.inr ⟨J,hj,by omega,?_⟩⟩
    have hl : timeEnergyMax M E n ω J < R := lt_of_not_ge fun h' => h.2 ⟨h.1,h'⟩
    linarith only [hl,(hs ω ha).2]
  have hd : Disjoint (G ∩ U) V := disjoint_left.mpr fun _ h hv => hv.2 h.2
  have hu := measureReal_mono (μ := μ) hsub
  rw [measureReal_union hd hmV] at hu
  have hV : μ.real V = μ.real B - μ.real U :=
    measureReal_sdiff (show U ⊆ B from inter_subset_left)
      ((completedFiltration M.toSamplerData n).le _ _ hU)
  have hv := mul_le_of_le_one_left (measureReal_nonneg (μ := μ) (s := V)) hp'
  have hp2 : exp (-(D+D)*population n) = p*p := by
    unfold p
    rw [← exp_add]
    congr 1
    ring
  rw [hp2]
  change p*p * μ.real A ≤ μ.real (A ∩ G)
  change 2*p*μ.real A ≤ μ.real B at hprob
  linarith only [mul_le_mul_of_nonneg_left hprob hp,hgain,hu,hv,measureReal_nonneg (μ := μ) (s := V),
    congrArg (fun t => p*t) hV]

end ParticleReview.Shrinking
