module

public import ParticleTimeEnergyExit
import CopyMultiplicity

/-! # A second reset at the first strict record after agreement

Only a record that keeps high energy is charged to the exceptional
probability. For all other records a second reset decreases the largest
live energy. The resulting events are disjoint for different exit times.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- Conditional bound for strict records with insufficient energy decrease. -/
def EnergyBad (E : Point d → ℝ) (n : ℕ) (R w q : ℝ) : Prop :=
  ∀ (j : ℕ) (A : Set (Noise M.toSamplerData n)),
    MeasurableSet[completedFiltration M.toSamplerData n j] A →
    (∀ ω ∈ A, R ≤ timeEnergyMax M E n ω j) →
    (runLaw M.toSamplerData n).real (A ∩ {ω |
      highest M n ω j < M.likelihood (birth M.toSamplerData n ω (j+1)) ∧
      timeEnergyMax M E n ω j - w ≤ E (birth M.toSamplerData n ω (j+1))}) ≤
    q * (runLaw M.toSamplerData n).real A

def energyGain (E : Point d → ℝ) (n : ℕ) (δ w : ℝ) (j K : ℕ) :
    Set (Noise M.toSamplerData n) :=
  {ω | stopIndex M.toSamplerData n ω δ ≤ K ∨ ∃ k, j ≤ k ∧ k ≤ K ∧
    timeEnergyMax M E n ω k ≤ timeEnergyMax M E n ω j - w}

private theorem energy_high_measurable (n j : ℕ) :
    Measurable[completedFiltration M.toSamplerData n j] (fun ω => highest M n ω j) :=
  measurable_timeEnergyMax M M.toSamplerData.likelihood_measurable n j

variable {E : Point d → ℝ} {D δ R w q : ℝ}

theorem energy_exit_step (hr : EnergyReset M D) (hE : Measurable E)
    (n j J k K : ℕ) (hj : j ≤ J) (hk : J+k+1+(n+2+(n+2)) ≤ K)
    (hq : 0 ≤ q) (hb : EnergyBad M E n R w q)
    (A : Set (Noise M.toSamplerData n)) (hA : MeasurableSet[completedFiltration M.toSamplerData n J] A)
    (he : ∀ ω ∈ A, R ≤ timeEnergyMax M E n ω J ∧
      timeEnergyMax M E n ω J ≤ timeEnergyMax M E n ω j) :
    let G := energyGain M E n δ w j K
    let μ := runLaw M.toSamplerData n
    let p := exp (-D*population n)
    p * μ.real (energyFlat M n J k A) + μ.real (G ∩ energyFlat M n J (k+1) A) ≤
      μ.real (G ∩ energyFlat M n J k A) + p * μ.real (energyFlat M n J (k+1) A) +
        p*q*μ.real A := by
  intro G μ p
  let F := completedFiltration M.toSamplerData n
  let U := energyFlat M n J k A
  let V := energyFlat M n J (k+1) A
  let l := J+k
  let Y (ω : Noise M.toSamplerData n) := birth M.toSamplerData n ω (l+1)
  let T (ω : Noise M.toSamplerData n) := timeEnergyMax M E n ω l - w
  let H := {ω | highest M n ω l < M.likelihood (Y ω)}
  let B := (U \ V) ∩ (H ∩ {ω | E (Y ω) < T ω})
  let Bad := U ∩ (H ∩ {ω | T ω ≤ E (Y ω)})
  have hU : MeasurableSet[F l] U := energyFlat_measurable M n J k hA
  have hV : MeasurableSet[F (l+1)] V := energyFlat_measurable M n J (k+1) hA
  have hF := F.mono (Nat.le_succ l)
  have hY : Measurable[F (l+1)] Y := measurable_birth_at_completion M.toSamplerData n l
  have hH : MeasurableSet[F (l+1)] H :=
    measurableSet_lt ((energy_high_measurable M n l).mono hF le_rfl)
      (M.toSamplerData.likelihood_measurable.comp hY)
  have hT : Measurable[F (l+1)] T :=
    ((measurable_timeEnergyMax M hE n l).mono hF le_rfl).sub_const _
  have hB : MeasurableSet[F (l+1)] B :=
    ((hF _ hU).diff hV).inter (hH.inter (measurableSet_lt (hE.comp hY) hT))
  have hbad : μ.real Bad ≤ q * μ.real A := by
    refine (hb l U hU ?_).trans (mul_le_mul_of_nonneg_left
      (measureReal_mono (show U ⊆ A from inter_subset_left)) hq)
    intro ω hω
    exact (he ω hω.1).1.trans_eq (energyFlat_max M E hω).symm
  have hpart : μ.real U ≤ μ.real V + μ.real B + q * μ.real A := by
    have hsub : μ.real U ≤ μ.real ((V ∪ B) ∪ Bad) := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [energyFlat_exit M n J k A] with ω hω
      intro h
      by_cases hv : ω ∈ V
      · exact Or.inl (Or.inl hv)
      have hx : ω ∈ H := hω h hv
      rcases lt_or_ge (E (Y ω)) (T ω) with hgood|hhigh
      · exact Or.inl (Or.inr ⟨⟨h,hv⟩,hx,hgood⟩)
      · exact Or.inr ⟨h,hx,hhigh⟩
    exact hsub.trans ((measureReal_union_le ..).trans (add_le_add (measureReal_union_le ..) hbad))
  let Q (i : Label n) := {ω | E (live M.toSamplerData n ω (l+1) i) ≤ timeEnergyMax M E n ω j - w}
  have hQ (i) : MeasurableSet[F (l+1)] (Q i) := by
    have hu := (measurable_pi_apply i).comp (Rare.live_completed M.toSamplerData n (l+1))
    have hjl : j ≤ l+1 := by unfold l; omega
    exact measurableSet_le (hE.comp hu)
      (((measurable_timeEnergyMax M hE n j).mono (F.mono hjl) le_rfl).sub_const _)
  have hrec (ω) (hω : ω ∈ B) : ∃ i, wideBest M n i ω (l+1) ∧ ω ∈ Q i := by
    obtain ⟨i,hi,hx⟩ := energy_record_best M n l ω hω.2.1
    refine ⟨i,hi,?_⟩
    change E (live M.toSamplerData n ω (l+1) i) ≤ _
    rw [hx]
    have ha := (energyFlat_max M E hω.1.1).le.trans (he ω hω.1.1.1).2
    exact (show E (Y ω) < T ω from hω.2.2).le.trans (sub_le_sub ha le_rfl)
  obtain ⟨i,W,hW,hpW,hsite⟩ := hr n (l+1) B Q hB hQ hrec
  have hd : Disjoint (G ∩ V) W :=
    disjoint_left.mpr fun ω hω hw => (hsite ω hw).1.1.2 hω.2
  have hs : (G ∩ V) ∪ W ⊆ G ∩ U := by
    rintro ω (h|h)
    · exact ⟨h.1,energyFlat_anti M n J A (Nat.le_succ k) h.2⟩
    obtain ⟨hb',hi,hs⟩ := hsite ω h
    refine ⟨Or.inr ⟨l+1+(n+2+(n+2)),by unfold l; omega,hk,?_⟩,hb'.1.1⟩
    rw [timeEnergyMax_eq_of_reset M E n ω _ hs]
    exact hi
  have ht := measureReal_mono (μ := μ) hs
  rw [measureReal_union hd (F.le _ _ hW)] at ht
  have hp : 0 ≤ p := (exp_pos _).le
  have hp' : p * μ.real B ≤ μ.real W := by
    change 2*p*μ.real B ≤ μ.real W at hpW
    linarith only [hpW,mul_nonneg hp (measureReal_nonneg (μ := μ) (s := B))]
  linarith only [mul_le_mul_of_nonneg_left hpart hp,ht,hp']

end ParticleReview.Shrinking
