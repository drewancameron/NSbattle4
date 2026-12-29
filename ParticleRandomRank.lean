module

public import Challenge

/-! # Randomized upper ranks for an arbitrary measurable score

The strict and closed upper tails bound the interval assigned to each score.
A persistent uniform coordinate chooses the position within that interval.
No condition on the atoms of the score distribution is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.RandomRank
variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
  {L : E → ℝ}

def above (L : E → ℝ) (c : ℝ) : ℝ := μ.real {y | c < L y}

def atom (L : E → ℝ) (c : ℝ) : ℝ := μ.real {y | c = L y}

def atLeast (L : E → ℝ) (c : ℝ) : ℝ := μ.real {y | c ≤ L y}

def rank (L : E → ℝ) (p : E × ℝ) : ℝ :=
  above μ L (L p.1) + p.2 * atom μ L (L p.1)

theorem above_antitone (L : E → ℝ) : Antitone (above μ L) :=
  fun _ _ h => measureReal_mono fun _ hy => lt_of_le_of_lt h hy

theorem atLeast_antitone (L : E → ℝ) : Antitone (atLeast μ L) :=
  fun _ _ h => measureReal_mono fun _ hy => le_trans h hy

theorem above_add_atom (hL : Measurable L) (c : ℝ) :
    above μ L c + atom μ L c = atLeast μ L c := by
  have hd : Disjoint {y | c < L y} {y | c = L y} :=
    disjoint_left.mpr fun _ h e => (ne_of_lt h) e
  have hu : {y | c < L y} ∪ {y | c = L y} = {y | c ≤ L y} := by
    ext y
    change c < L y ∨ c = L y ↔ c ≤ L y
    exact le_iff_lt_or_eq.symm
  rw [above, atom, ← measureReal_union hd (measurableSet_eq_fun measurable_const hL), hu]
  rfl

theorem measurable_rank (hL : Measurable L) : Measurable (rank μ L) := by
  have ha : Measurable (above μ L) := (above_antitone μ L).measurable
  have he : Measurable (atom μ L) := by
    have h : atom μ L = atLeast μ L - above μ L := by
      funext c
      simp only [Pi.sub_apply, ← above_add_atom μ hL, add_sub_cancel_left]
    rw [h]
    exact (atLeast_antitone μ L).measurable.sub ha
  exact (ha.comp (hL.comp measurable_fst)).add (measurable_snd.mul (he.comp (hL.comp measurable_fst)))

theorem rank_bounds (hL : Measurable L) (p : E × ℝ) (hu : p.2 ∈ Icc (0:ℝ) 1) :
    rank μ L p ∈ Icc (above μ L (L p.1)) (atLeast μ L (L p.1)) := by
  have ha : 0 ≤ atom μ L (L p.1) := measureReal_nonneg
  rw [← above_add_atom μ hL]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hu.1 ha),
    add_le_add le_rfl (mul_le_of_le_one_left ha hu.2)⟩

theorem rank_mem (hL : Measurable L) (p : E × ℝ) (hu : p.2 ∈ Icc (0:ℝ) 1) :
    rank μ L p ∈ Icc (0:ℝ) 1 := by
  have h := rank_bounds μ hL p hu
  exact ⟨le_trans measureReal_nonneg h.1, le_trans h.2 measureReal_le_one⟩

/-- If the first score is greater, its entire interval precedes the second. -/
theorem atLeast_le_above {a b : ℝ} (L : E → ℝ) (h : a < b) :
    atLeast μ L b ≤ above μ L a :=
  measureReal_mono fun _ hy => lt_of_lt_of_le h hy

theorem rank_le_of_score_lt (hL : Measurable L) {p q : E × ℝ}
    (hp : p.2 ∈ Icc (0:ℝ) 1) (hq : q.2 ∈ Icc (0:ℝ) 1) (h : L q.1 < L p.1) :
    rank μ L p ≤ rank μ L q :=
  (rank_bounds μ hL p hp).2.trans ((atLeast_le_above μ L h).trans (rank_bounds μ hL q hq).1)

theorem ae_coordinate : ∀ᵐ p ∂μ.prod unitDraw, p.2 ∈ Ioo (0:ℝ) 1 :=
  (measurePreserving_snd (μ := μ) (ν := unitDraw)).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Ioo)

end ParticleReview.RandomRank
