module

public import ParticleSliceCharge
public import ParticleSliceFresh

/-! # A bounded potential stopped at the first positive deletion

Before a positive deletion the potential counts positive live labels.
At that deletion it takes the value N+1 permanently, strictly above
every possible live count. The next event uses only the recorded past,
the current cloud and the fresh independent block. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
open scoped Classical
namespace ParticleReview.Slice
open Menu Pool

abbrev Past (X : Type) (n k : ℕ) :=
  (Fin k → (Label n → X) × OrderCode n × Fin (n+1)) × (Label n → X)

variable {X Ω : Type} {n k : ℕ}

def done (z L : X → ℝ) {n k : ℕ} (p : Past X n k) : Prop :=
  ∃ j : Fin k, 0 < L ((p.1 j).1 (victimRank z (p.1 j).1 (p.1 j).2.1))

def potential (z L : X → ℝ) {n k : ℕ} (p : Past X n k) : ℝ :=
  if done z L p then population n + 1 else charge L p.2

def nextPotential (z L : X → ℝ) (F : ℝ → X → Ω → X) {n k : ℕ} (p : Past X n k)
    (e : DirectEvent Ω n) : ℝ :=
  if done z L p ∨ 0 < L (p.2 (victimRank z p.2 e.1)) then population n + 1
  else charge L (directUpdate z F k p.2 e).1

section Measurability
variable [MeasurableSpace X] [MeasurableSpace Ω] {z L : X → ℝ} {F : ℝ → X → Ω → X}

theorem measurableSet_done (hz : Measurable z) (hL : Measurable L) (n k : ℕ) :
    MeasurableSet {p : Past X n k | done z L p} := by
  simp only [done,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  have hj : Measurable (fun p : Past X n k => p.1 j) := measurable_fst.eval
  have hv := (measurable_victimRank hz n).comp (hj.fst.prodMk hj.snd.fst)
  exact measurableSet_lt measurable_const (hL.comp (Mix.measurable_select hj.fst hv))

theorem measurable_potential (hz : Measurable z) (hL : Measurable L) (n k : ℕ) :
    Measurable (potential (n := n) (k := k) z L) :=
  Measurable.ite (measurableSet_done hz hL n k) measurable_const
    ((measurable_charge hL n).comp measurable_snd)

theorem measurable_nextPotential (hz : Measurable z) (hL : Measurable L)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (n k : ℕ) :
    Measurable (Function.uncurry (nextPotential (n := n) (k := k) z L F)) := by
  have hv : Measurable (fun t : Past X n k × DirectEvent Ω n =>
      victimRank z t.1.2 t.2.1) :=
    (measurable_victimRank hz n).comp (measurable_fst.snd.prodMk measurable_snd.fst)
  have hd : MeasurableSet {t : Past X n k × DirectEvent Ω n | done z L t.1} :=
    (measurableSet_done hz hL n k).preimage measurable_fst
  have hm := (measurable_directUpdate hz hF n k).fst
  exact Measurable.ite (hd.union (measurableSet_lt measurable_const
    (hL.comp (Mix.measurable_select measurable_fst.snd hv)))) measurable_const
    ((measurable_charge hL n).comp (hm.comp (measurable_fst.snd.prodMk measurable_snd)))

end Measurability

variable (z L : X → ℝ)

theorem potential_nonneg (p : Past X n k) : 0 ≤ potential z L p := by
  unfold potential
  split
  · unfold population; positivity
  · exact charge_nonneg L _

theorem potential_le (p : Past X n k) : potential z L p ≤ population n + 1 := by
  unfold potential
  split
  · exact le_rfl
  · exact (charge_le L _).trans (le_add_of_nonneg_right zero_le_one)

variable (F : ℝ → X → Ω → X)

theorem nextPotential_nonneg (p : Past X n k) (e : DirectEvent Ω n) :
    0 ≤ nextPotential z L F p e := by
  unfold nextPotential
  split
  · unfold population; positivity
  · exact charge_nonneg L _

theorem nextPotential_le (p : Past X n k) (e : DirectEvent Ω n) :
    nextPotential z L F p e ≤ population n + 1 := by
  unfold nextPotential
  split
  · exact le_rfl
  · exact (charge_le L _).trans (le_add_of_nonneg_right zero_le_one)

theorem done_past_iff (k : ℕ) (ζ : DirectNoise X Ω n) :
    done z L (past z F k ζ) ↔ paid z L (directHistory z F n ζ) k := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,j.isLt,hj⟩
  · rintro ⟨j,hj,hpos⟩
    exact ⟨⟨j,hj⟩,hpos⟩

theorem nextPotential_past (k : ℕ) (ζ : DirectNoise X Ω n) :
    nextPotential z L F (past z F k ζ) (ζ.2 k) = potential z L (past z F (k+1) ζ) := by
  let p := past z F k ζ
  have hd : done z L (past z F (k+1) ζ) ↔
      done z L p ∨ 0 < L (p.2 (victimRank z p.2 (ζ.2 k).1)) := by
    rw [done_past_iff]
    constructor
    · rintro ⟨j,hj,hpos⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact Or.inl ⟨⟨j,hlt⟩,hpos⟩
      · exact Or.inr hpos
    · rintro (⟨j,hpos⟩ | hpos)
      · exact ⟨j,Nat.lt_succ_of_lt j.isLt,hpos⟩
      · exact ⟨k,Nat.lt_succ_self k,hpos⟩
  rw [potential,if_congr hd rfl rfl]
  rfl

end ParticleReview.Slice
