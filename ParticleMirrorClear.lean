module

public import ParticleMirrorClearRank

/-! # Clearance by the square of the population for one reflection

Charge each label one unit for every initial pair maximum at or below
its current rank. The live total starts below or at N². Until the cut
at one half clears, each replacement loses at least the charge for the
victim's own initial pair. This counts ties with their multiplicities. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview
variable {d n : ℕ} (M : Model d)

private def pairTop (z : ℝ) := max z (mirrorRank z)

private theorem pairTop_reflect {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) :
    pairTop (mirrorRank z) = pairTop z := by
  rw [pairTop,pairTop,mirrorRank_mirrorRank hz,max_comm]

private theorem pairTop_bad {z : ℝ} (hz : 1/2 ≤ z) : pairTop z = z := by
  rw [pairTop,mirrorRank_of_ne (by linarith)]
  exact max_eq_left (by linarith)

private theorem pairTop_ne_half {z : ℝ} (hz : z ≠ 1/2) : pairTop z ≠ 1/2 := by
  by_cases h : z = 0
  · norm_num [h,pairTop]
  rw [pairTop,mirrorRank_of_ne h]
  rcases le_total z (1-z) with he|he
  · rw [max_eq_right he]
    exact fun h => hz (by linarith)
  · rwa [max_eq_left he]

private def charge (I : Label n → ℝ) (z : ℝ) : ℝ :=
  ∑ i, if I i ≤ z then (1:ℝ) else 0

private theorem charge_nonneg (I : Label n → ℝ) (z : ℝ) : 0 ≤ charge I z :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

private theorem charge_le (I : Label n → ℝ) (z : ℝ) : charge I z ≤ n+2 := by
  have he : (∑ _ : Label n, (1:ℝ)) = n+2 := by simp [Label]
  rw [← he]
  exact Finset.sum_le_sum fun _ _ => by split <;> norm_num

private theorem charge_loss (I : Label n → ℝ) {x y : ℝ} (h : x < y)
    (hi : ∃ j, I j = y) : charge I x + 1 ≤ charge I y := by
  obtain ⟨j,rfl⟩ := hi
  unfold charge
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (fun i => if I i ≤ I j then (1:ℝ) else 0) (Finset.mem_univ j),
    ite_eq_right h.not_ge,ite_eq_left le_rfl,add_zero]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro l _
  split_ifs with hx hy
  · exact le_rfl
  · exact (hy (hx.trans h.le)).elim
  · exact zero_le_one
  · exact le_rfl

/-- At N² completed events every live rank is strictly below one half.
The row event is independent of the particular larger cutoff chosen. -/
theorem mirror_clearance (hT : M.T = 1) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n,
      (mirrorSchedule M).currentMass n ω ((n+2)^2) < 1/2 := by
  let S := mirrorSchedule M
  filter_upwards [mirrorBirth_rank M hT n,mirrorInitial_ne_half M n] with ω hbirth hinit
  let I := fun i : Label n => pairTop (M.mass (ω.1 i))
  let X := fun k => S.live n ω k
  let q := S.currentMass n ω
  let seed (k : ℕ) := (victim M.toSamplerData (X k) (ω.2 k).1).succAbove (ω.2 k).2.1
  let z := fun k => M.mass (X k (seed k))
  have hb (k) : M.mass (S.birth n ω (k+1)) =
      if mirrorRank (z k) < q k then mirrorRank (z k) else z k := hbirth k
  have horbit (k : ℕ) (i : Label n) : ∃ j, I j = pairTop (M.mass (X k i)) := by
    induction k generalizing i with
    | zero => exact ⟨i,rfl⟩
    | succ k ih =>
      let v := victim M.toSamplerData (X k) (ω.2 k).1
      change ∃ j, I j = pairTop (M.mass (Function.update (X k) v (S.birth n ω (k+1)) i))
      by_cases h : i = v
      · rw [h,Function.update_self,hb]
        split
        · rw [pairTop_reflect (z := z k) ⟨ENNReal.toReal_nonneg,M.mass_lt_one _⟩]
          exact ih (seed k)
        · exact ih (seed k)
      · rw [Function.update_of_ne h]
        exact ih i
  have htop (k : ℕ) (hk : 1/2 ≤ q k) : ∃ j, I j = q k := by
    have ho : ∃ j, I j = pairTop (M.mass (S.deleted n ω (k+1))) :=
      horbit k (victim M.toSamplerData (X k) (ω.2 k).1)
    rwa [S.mass_deleted_succ,pairTop_bad hk] at ho
  have hstrict (k : ℕ) (hk : 1/2 ≤ q k) : M.mass (S.birth n ω (k+1)) < q k := by
    obtain ⟨j,hj⟩ := htop k hk
    have ht : 1/2 < q k := hk.lt_of_ne fun h => pairTop_ne_half (hinit j) (hj.trans h.symm)
    rw [hb]
    split
    · assumption
    · rename_i hh
      have hz : z k ≤ q k := S.mass_live_le_currentMass n ω k (seed k)
      apply hz.lt_of_ne
      intro he
      rw [he,mirrorRank_of_ne (by linarith)] at hh
      linarith
  let f := fun x => charge I (M.mass x)
  let V := fun k => ∑ i, f (X k i)
  have hpos (k : ℕ) (hk : 1/2 ≤ q k) : 1 ≤ V k := by
    let v := victim M.toSamplerData (X k) (ω.2 k).1
    have hv : M.mass (X k v) = q k := S.mass_deleted_succ n ω k
    have hl := charge_loss I (hstrict k hk) (htop k hk)
    apply le_trans _ (Finset.single_le_sum (f := fun i => f (X k i))
      (fun _ _ => charge_nonneg _ _) (Finset.mem_univ v))
    unfold f
    rw [hv]
    exact (le_add_of_nonneg_left (charge_nonneg _ _)).trans hl
  have hstep (k : ℕ) (hk : 1/2 ≤ q k) : V (k+1) + 1 ≤ V k := by
    have h : V (k+1) - V k =
        charge I (M.mass (S.birth n ω (k+1))) - charge I (M.mass (S.deleted n ω (k+1))) :=
      S.liveSum_succ_sub n ω k f
    rw [S.mass_deleted_succ] at h
    change V (k+1) - V k = _ - charge I (q k) at h
    linarith [charge_loss I (hstrict k hk) (htop k hk)]
  let J := (n+2)^2
  by_contra! hbad
  have hall (k : ℕ) (hk : k ≤ J) : 1/2 ≤ q k := hbad.trans (S.antitone_currentMass n ω hk)
  have hd (k : ℕ) (hk : k ≤ J) : V k + k ≤ V 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' := (Nat.le_succ k).trans hk
      rw [Nat.cast_succ]
      linarith [ih hk',hstep k (hall k hk')]
  have h0 : V 0 ≤ (J:ℝ) := by
    apply (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => charge_le I (M.mass (X 0 i)))).trans_eq
    simp [J,Label,sq,mul_add]
  exact absurd (hpos J (hall J le_rfl)) (by linarith [hd J le_rfl])

/-- One event of probability one covers every later index and every
threshold at or above one half. -/
theorem mirror_clearance_uniform (hT : M.T = 1) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k ≥ (n+2)^2, ∀ a : ℝ, 1/2 ≤ a →
      (mirrorSchedule M).currentMass n ω k < a := by
  filter_upwards [mirror_clearance M hT n] with ω hω k hk a ha
  exact ((mirrorSchedule M).antitone_currentMass n ω hk).trans_lt (hω.trans_le ha)

end ParticleReview
