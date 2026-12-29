module

public import ParticleTimeFreeStep
public import ParticleTimeFreePath

/-! # Factorial gain in both preparatory phases

At the r-th success of either population of births the conditional
estimate has a factor r, starting at one. Multiplying the factors gives
one factorial per phase. The remaining births involve only ties.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {ε b δ : ℝ}

private def freeBlock (ε : ℝ) (n j : ℕ) (i : Label n) (l : ℕ) (δ : ℝ) :
    Set (Noise M.toSamplerData n) :=
  {ω | (j < stopIndex M.toSamplerData n ω δ ∧ wideBest M n i ω j) ∧
    ∀ k < l, freeBirth M ε n i ω j k}

private theorem freeBlock_succ (n j : ℕ) (i : Label n) (l : ℕ) :
    freeBlock M ε n j i (l+1) δ = freeBlock M ε n j i l δ ∩
      {ω | freeBirth M ε n i ω j l} := by
  ext ω
  exact ⟨fun h => ⟨⟨h.1,fun k hk => h.2 k (Nat.lt_succ_of_lt hk)⟩,h.2 l l.lt_succ_self⟩,
    fun h => ⟨h.1.1,fun k hk => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h'|rfl
      · exact h.1.2 k h'
      · exact h.2⟩⟩

private theorem freeBlock_measurable (hδ : 0 < δ) (ε : ℝ) (n j : ℕ) (i : Label n) (l : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n (j+l)] (freeBlock M ε n j i l δ) := by
  induction l with
  | zero =>
    simpa [freeBlock, Set.inter_def] using
      (time_hold_survival_measurable M n j hδ).inter (measurable_wideBest M n i j)
  | succ l ih =>
    rw [freeBlock_succ,← Nat.add_assoc]
    exact ((completedFiltration M.toSamplerData n).mono (Nat.le_succ _) _ ih).inter
      (measurable_freeBirth M ε n i j l)

private theorem freeBlock_cover (ε δ : ℝ) (n j : ℕ) :
    ∃ i : Label n, (runLaw M.toSamplerData n).real {ω | j < stopIndex M.toSamplerData n ω δ} ≤
      population n * (runLaw M.toSamplerData n).real (freeBlock M ε n j i 0 δ) := by
  let μ := runLaw M.toSamplerData n
  let A := fun i => freeBlock M ε n j i 0 δ
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => μ.real (A i)) Finset.univ_nonempty
  have hs : {ω | j < stopIndex M.toSamplerData n ω δ} ⊆ ⋃ i, A i := by
    intro ω h
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a => M.likelihood (live M.toSamplerData n ω j a))
    exact mem_iUnion.mpr ⟨a,⟨h,ha.symm⟩,fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  refine ⟨i,(measureReal_mono hs).trans ((measureReal_iUnion_fintype_le A).trans ?_)⟩
  exact (Finset.sum_le_sum hi).trans_eq (by simp [Label, population, A, μ])

variable (hε : ε ≤ 1/2) (hb : b ∈ Ioc (0:ℝ) ((1/2:ℝ)^M.T)) (hk : FreeKernel M ε b)
  (hδ : 0 < δ)
include hε hb hk hδ

private theorem freeBlock_phase (n j : ℕ) (i : Label n) (a : ℕ) (ha : a = 0 ∨ a = n+2)
    (r : ℕ) (hr : r ≤ n+2) :
    (r.factorial:ℝ) * (b / (2 * population n))^r *
      (runLaw M.toSamplerData n).real (freeBlock M ε n j i a δ) ≤
      (runLaw M.toSamplerData n).real (freeBlock M ε n j i (a+r) δ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsmall : a+r < n+2+(n+2) := by omega
    have hid : (if a+r < n+2 then a+r else a+r-(n+2)) = r := by split <;> omega
    have hb0 := hb.1
    rw [← Nat.add_assoc,freeBlock_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ']
    have he : ((r:ℝ)+1) * r.factorial *
        (b/(2*population n)*(b/(2*population n))^r) =
        ((r:ℝ)+1)*(b/(2*population n)) * (r.factorial*(b/(2*population n))^r) := by ring
    rw [he,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by unfold population; positivity)).trans
      (free_step M hk hb n j (a+r) r i _ (freeBlock_measurable M hδ ε n j i (a+r)) ?_ ?_)
    · intro ω h
      obtain ⟨h₁,h₂,_⟩ := free_path M hε n i ω j (a+r) h.1.2 h.2
      exact ⟨h₁,h₂⟩
    · intro ω h
      have hx := free_path_eligible M hε n i ω j (a+r) h.1.2 h.2 hsmall
      rw [hid] at hx
      exact hx

private theorem freeBlock_ties (n j : ℕ) (i : Label n) (m : ℕ) :
    (((n+2).factorial:ℝ)*(b/(2*population n))^(n+2))^2 * ((1/2:ℝ)^M.T)^m *
      (runLaw M.toSamplerData n).real (freeBlock M ε n j i 0 δ) ≤
      (runLaw M.toSamplerData n).real (freeBlock M ε n j i (n+2+(n+2)+m) δ) := by
  induction m with
  | zero =>
    rw [pow_zero,mul_one,sq,mul_assoc]
    have h₁ := freeBlock_phase M hε hb hk hδ n j i 0 (Or.inl rfl) (n+2) le_rfl
    rw [zero_add] at h₁
    have hb0 := hb.1
    exact (mul_le_mul_of_nonneg_left h₁ (by unfold population; positivity)).trans
      (freeBlock_phase M hε hb hk hδ n j i (n+2) (Or.inr rfl) (n+2) le_rfl)
  | succ m ih =>
    rw [← Nat.add_assoc _ m 1,freeBlock_succ,pow_succ' _ m,mul_left_comm _ ((1/2:ℝ)^M.T),
      mul_assoc ((1/2:ℝ)^M.T)]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans
      (free_tie_step M n j (n+2+(n+2)+m) i _ (by omega)
        (freeBlock_measurable M hδ ε n j i _) ?_)
    exact fun ω h => (free_path M hε n i ω j _ h.1.2 h.2).2.2 (Nat.le_add_right ..)

/-- For each fixed row and tolerance a block has a positive chance of a strict hit,
conditionally on survival to the start of the block. -/
theorem freeBlock_survival (n j m : ℕ) (hm : exp (-(m:ℝ) / population n) < δ/(1+δ)) :
    (runLaw M.toSamplerData n).real {ω | j+(n+2+(n+2)+m+1) < stopIndex M.toSamplerData n ω δ} ≤
      (1 - (((n+2).factorial:ℝ)*(b/(2*population n))^(n+2))^2 *
        ((1/2:ℝ)^M.T)^m / population n) *
      (runLaw M.toSamplerData n).real {ω | j < stopIndex M.toSamplerData n ω δ} := by
  let l := n+2+(n+2)+m
  let μ := runLaw M.toSamplerData n
  let A (k : ℕ) := {ω | k < stopIndex M.toSamplerData n ω δ}
  obtain ⟨i,hi⟩ := freeBlock_cover M ε δ n j
  have hd : Disjoint (A (j+(l+1))) (freeBlock M ε n j i l δ) := by
    refine disjoint_left.mpr fun ω h g => ?_
    have hu := free_stop_path M hε n i ω j m hδ hm g.1.2 g.2
    exact (not_lt_of_ge (hu.trans (Nat.add_le_add_left (Nat.le_succ l) j))) h
  have hs : A (j+(l+1)) ∪ freeBlock M ε n j i l δ ⊆ A j := union_subset
    (fun _ h => lt_of_le_of_lt (Nat.le_add_right ..) h) (fun _ h => h.1.1)
  have h := measureReal_mono (μ := μ) hs
  rw [measureReal_union hd ((completedFiltration M.toSamplerData n).le _ _
    (freeBlock_measurable M hδ ε n j i l))] at h
  let p := (((n+2).factorial:ℝ)*(b/(2*population n))^(n+2))^2 * ((1/2:ℝ)^M.T)^m
  have hp : p / population n * μ.real (A j) ≤ μ.real (freeBlock M ε n j i l δ) := by
    have hn : 0 < population n := by unfold population; positivity
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀' hn).mpr hi)
      (by unfold p; positivity)).trans (freeBlock_ties M hε hb hk hδ n j i m)
  change μ.real (A (j+(l+1))) ≤ (1-p/population n)*μ.real (A j)
  linarith only [h,hp]

end ParticleReview.Shrinking
