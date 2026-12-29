module

public import ParticleTimeWideDefs
public import ParticleTimeHoldPath
import ProofPlan

/-! # Preparing the cloud for births at the highest live likelihood

Track a fixed label initially attaining the maximum. As long as its
location stays fixed, each replacement removes one label below the
required proposal quantile whenever any such label remains. Deleting
the tracked label is possible only on a complete likelihood tie. The
replacement then has the same likelihood and the whole cloud already
meets the quantile condition at the new location.
-/

@[expose] public section
noncomputable section
open Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private def belowCount (ε : ℝ) (n : ℕ) (i : Label n)
    (ω : Noise M.toSamplerData n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun a => holdCDF M (live M.toSamplerData n ω k i)
    (M.likelihood (live M.toSamplerData n ω k a)) < ε).card

variable {ε : ℝ}

private theorem belowCount_step (hε : ε ≤ 1/2)
    (n : ℕ) (i : Label n) (ω : Noise M.toSamplerData n) (k : ℕ)
    (hi : wideBest M n i ω k) (hb' : wideBirth M ε n i ω k) :
    wideBest M n i ω (k+1) ∧
    belowCount M ε n i ω (k+1) ≤ belowCount M ε n i ω k - 1 := by
  let F := holdCDF M
  have hmono := holdCDF_mono M
  have hself (x : Point d) : ε ≤ F x (M.likelihood x) := hε.trans (holdCDF_half M x)
  let D := M.toSamplerData
  let X := live D n ω
  let Y (l : ℕ) (a : Label n) := M.likelihood (X l a)
  let bad (l : ℕ) := Finset.univ.filter fun a => F (X l i) (Y l a) < ε
  let v := victim D (X k) (ω.2 k).1
  have hv : Y (k+1) v = M.likelihood (birth D n ω (k+1)) := by
    unfold Y v X
    rw [live, Function.update_self]
    rfl
  have hu (a : Label n) (ha : a ≠ v) : X (k+1) a = X k a := by
    unfold X
    rw [live, Function.update_of_ne ha]
  have bound (a : Label n) : Y k a ≤ highest M n ω k :=
    Finset.le_sup' (Y k) (Finset.mem_univ a)
  have low (a : Label n) : Y k v ≤ Y k a := ProofPlan.victim_min D (X k) (ω.2 k).1 a
  unfold wideBest at hi
  have hb : M.likelihood (birth D n ω (k+1)) = highest M n ω k ∨
      (i ≠ v ∧ M.likelihood (birth D n ω (k+1)) ≤ highest M n ω k ∧
       ε ≤ F (X k i) (M.likelihood (birth D n ω (k+1)))) := by
    unfold wideBirth wideTarget at hb'
    split at hb'
    · exact Or.inl (Eq.trans hb' hi)
    · rename_i hnot
      have hne : i ≠ v := by
        intro he
        apply hnot
        intro a
        exact (hself (X k i)).trans (hmono _ (show Y k i ≤ Y k a from he ▸ low a))
      exact Or.inr ⟨hne, hb'.1.trans hi.le, hb'.2⟩
  have hnew : Y (k+1) i = highest M n ω k := by
    by_cases h : i = v
    · rw [h, hv]
      exact hb.resolve_right fun h' => h'.1 h
    · exact (congrArg M.likelihood (hu i h)).trans hi
  constructor
  · refine le_antisymm (Finset.le_sup' (Y (k+1)) (Finset.mem_univ i)) ?_
    refine Finset.sup'_le _ _ fun a _ => le_trans ?_ hnew.ge
    by_cases h : a = v
    · rw [h]
      exact hv.le.trans (hb.elim Eq.le fun h' => h'.2.1)
    · exact (congrArg M.likelihood (hu a h)).le.trans (bound a)
  · change (bad (k+1)).card ≤ (bad k).card - 1
    by_cases h : i = v
    · have he : bad (k+1) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro a ha
        have hl : Y (k+1) i ≤ Y (k+1) a := by
          by_cases hv' : a = v
          · rw [h,hv']
          · exact hnew.le.trans (hi.ge.trans (by
              change Y k i ≤ Y (k+1) a
              rw [h]
              exact (low a).trans (congrArg M.likelihood (hu a hv')).ge))
        exact (Finset.mem_filter.mp ha).2.not_ge
          ((hself (X (k+1) i)).trans (hmono _ hl))
      simp [he]
    have hgood : ε ≤ F (X k i) (Y (k+1) v) := by
      rw [hv]
      rcases hb with he|h'
      · rw [he, ← hi]
        exact hself _
      · exact h'.2.2
    have hs : bad (k+1) ⊆ (bad k).erase v := by
      intro a ha
      have hy := (Finset.mem_filter.mp ha).2
      rw [hu i h] at hy
      have hne : a ≠ v := by rintro rfl; exact hy.not_ge hgood
      refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩⟩
      exact (congrArg (F (X k i)) (congrArg M.likelihood (hu a hne))).ge.trans_lt hy
    by_cases he : (bad (k+1)).Nonempty
    · obtain ⟨a, ha⟩ := he
      have hy := (Finset.mem_filter.mp (Finset.mem_erase.mp (hs ha)).2).2
      have hm : v ∈ bad k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hmono _ (low a)).trans_lt hy⟩
      exact (Finset.card_le_card hs).trans_eq (Finset.card_erase_of_mem hm)
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- The tracked label remains a maximizer, including after a complete tie. -/
theorem wide_best_succ (hε : ε ≤ 1/2) (n : ℕ) (i : Label n)
    (ω : Noise M.toSamplerData n) (j : ℕ)
    (hi : wideBest M n i ω j) (hb : wideBirth M ε n i ω j) :
    wideBest M n i ω (j+1) :=
  (belowCount_step M hε n i ω j hi hb).1

/-- After the first population of successful births every live likelihood
is at or above the required quantile, and this persists through the block. -/
theorem wide_ready_path (hε : ε ≤ 1/2) (n : ℕ) (i : Label n)
    (ω : Noise M.toSamplerData n) (j l : ℕ) (hi : wideBest M n i ω j)
    (hb : ∀ k < l, wideBirth M ε n i ω (j+k)) (hl : n+2 ≤ l) :
    wideBest M n i ω (j+l) ∧ wideReady M ε n i ω (j+l) := by
  have h (t : ℕ) (ht : t ≤ l) :
      wideBest M n i ω (j+t) ∧ belowCount M ε n i ω (j+t) ≤ n+2-t := by
    induction t with
    | zero =>
      refine ⟨hi, ?_⟩
      unfold belowCount
      refine (Finset.card_filter_le _ _).trans ?_
      simp [Label]
    | succ t ih =>
      obtain ⟨hi',hc⟩ := ih (by omega)
      obtain ⟨hm,hc'⟩ := belowCount_step M hε n i ω (j+t) hi' (hb t ht)
      exact ⟨hm,hc'.trans (by omega)⟩
  obtain ⟨hi',hc⟩ := h l le_rfl
  refine ⟨hi', fun a => le_of_not_gt fun ha => ?_⟩
  have hp : 0 < belowCount M ε n i ω (j+l) :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  omega

private theorem wide_copies (hε : ε ≤ 1/2) (n : ℕ) (i : Label n)
    (ω : Noise M.toSamplerData n) (j l : ℕ) (hi : wideBest M n i ω j)
    (hb : ∀ k < l, wideBirth M ε n i ω (j+k)) (k : ℕ) (hp : n+2+k < l) :
    M.likelihood (birth M.toSamplerData n ω (j+(n+2)+k+1)) = highest M n ω (j+(n+2)+k) := by
  obtain ⟨him,hr⟩ := wide_ready_path M hε n i ω j (n+2+k) hi
    (fun t ht => hb t (ht.trans hp)) (by omega)
  have hy := hb (n+2+k) hp
  unfold wideBirth wideTarget at hy
  rw [ite_eq_left hr] at hy
  rw [Nat.add_assoc j (n+2) k]
  exact Eq.trans hy him

/-- After two populations of successful births all labels share the
highest likelihood for the rest of the block. -/
theorem wide_all_best (hε : ε ≤ 1/2) (n : ℕ) (i : Label n)
    (ω : Noise M.toSamplerData n) (j l : ℕ) (hi : wideBest M n i ω j)
    (hb : ∀ k < l, wideBirth M ε n i ω (j+k)) (hl : n+2+(n+2) ≤ l) :
    ∀ a : Label n, wideBest M n a ω (j+l) := by
  have hc := time_hold_cloud M n (j+(n+2)) (l-(n+2+(n+2))) ω
    (fun k hk => wide_copies M hε n i ω j l hi hb k (by omega))
    (j+l) (by omega) (by omega)
  have him := (wide_ready_path M hε n i ω j l hi hb (by omega)).1
  exact fun a => (hc a).trans ((hc i).symm.trans him)

/-- One population of preparatory replacements followed by births at
the highest likelihood forces the strict test by the block endpoint. -/
theorem wide_stop_path (hε : ε ≤ 1/2) (n : ℕ) (i : Label n)
    (ω : Noise M.toSamplerData n) (j m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hm : exp (-(m:ℝ)/population n) < δ/(1+δ))
    (hi : wideBest M n i ω j)
    (hb : ∀ k < (n+2)+(n+2)+m, wideBirth M ε n i ω (j+k)) :
    stopIndex M.toSamplerData n ω δ ≤ j + ((n+2)+(n+2)+m) := by
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  refine time_hold_path M n (j+(n+2)) m ω hδ hm ?_
  exact fun k hk => wide_copies M hε n i ω j _ hi hb k (by omega)

end ParticleReview.Shrinking
