module

public import ParticleTimeFreePhase
import all ParticleTimeFreePhase
import all ParticleTimeFreeBlock

/-! # Preparing a tie conditionally on any surviving prefix

The factorial estimate from each phase also holds after imposing an
arbitrary event known at the start of the block. The initial choice
of the tracked label costs at most a factor of the population.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {ε b δ : ℝ}

private theorem volume_cover (ε : ℝ) (n j : ℕ) (A : Set (Noise M.toSamplerData n))
    (hs : ∀ ω ∈ A, j < stopIndex M.toSamplerData n ω δ) :
    ∃ i : Label n, (runLaw M.toSamplerData n).real A ≤ population n *
      (runLaw M.toSamplerData n).real (A ∩ freeBlock M ε n j i 0 δ) := by
  let μ := runLaw M.toSamplerData n
  let B := fun i => A ∩ freeBlock M ε n j i 0 δ
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => μ.real (B i)) Finset.univ_nonempty
  have ht : A ⊆ ⋃ i, B i := by
    intro ω h
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a => M.likelihood (live M.toSamplerData n ω j a))
    exact mem_iUnion.mpr ⟨a,h,⟨hs ω h,ha.symm⟩,fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  refine ⟨i,(measureReal_mono ht).trans ((measureReal_iUnion_fintype_le B).trans ?_)⟩
  exact (Finset.sum_le_sum hi).trans_eq (by simp [Label, population, B, μ])

private theorem volume_block_measurable (hδ : 0 < δ) (ε : ℝ) (n j : ℕ) (i : Label n)
    (A : Set (Noise M.toSamplerData n)) (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (k : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n (j+k)] (A ∩ freeBlock M ε n j i k δ) :=
  ((completedFiltration M.toSamplerData n).mono (Nat.le_add_right j k) _ hA).inter
    (freeBlock_measurable M hδ ε n j i k)

private theorem volume_phase (hε : ε ≤ 1/2) (hb : b ∈ Ioc (0:ℝ) ((1/2:ℝ)^M.T))
    (hk : FreeKernel M ε b) (hδ : 0 < δ) (n j : ℕ) (i : Label n)
    (A : Set (Noise M.toSamplerData n)) (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (a : ℕ) (ha : a = 0 ∨ a = n+2)
    (r : ℕ) (hr : r ≤ n+2) :
    (r.factorial:ℝ) * (b / (2 * population n))^r *
      (runLaw M.toSamplerData n).real (A ∩ freeBlock M ε n j i a δ) ≤
      (runLaw M.toSamplerData n).real (A ∩ freeBlock M ε n j i (a+r) δ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsmall : a+r < n+2+(n+2) := by omega
    have hid : (if a+r < n+2 then a+r else a+r-(n+2)) = r := by split <;> omega
    have hb0 := hb.1
    rw [← Nat.add_assoc,freeBlock_succ,← Set.inter_assoc,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_succ,pow_succ']
    have he : ((r:ℝ)+1) * r.factorial *
        (b/(2*population n)*(b/(2*population n))^r) =
        ((r:ℝ)+1)*(b/(2*population n)) * (r.factorial*(b/(2*population n))^r) := by ring
    rw [he,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by unfold population; positivity)).trans
      (free_step M hk hb n j (a+r) r i _ (volume_block_measurable M hδ ε n j i A hA (a+r)) ?_ ?_)
    · intro ω h
      obtain ⟨h₁,h₂,_⟩ := free_path M hε n i ω j (a+r) h.2.1.2 h.2.2
      exact ⟨h₁,h₂⟩
    · intro ω h
      have hx := free_path_eligible M hε n i ω j (a+r) h.2.1.2 h.2.2 hsmall
      rw [hid] at hx
      exact hx

private theorem time_volume_prep (hε : ε ≤ 1/2) (hb : b ∈ Ioc (0:ℝ) ((1/2:ℝ)^M.T))
    (hk : FreeKernel M ε b) (hδ : 0 < δ) (n j : ℕ)
    (A : Set (Noise M.toSamplerData n)) (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hs : ∀ ω ∈ A, j < stopIndex M.toSamplerData n ω δ) :
    ∃ i : Label n, ((((n+2).factorial:ℝ)*(b/(2*population n))^(n+2))^2 / population n) *
      (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (A ∩ freeBlock M ε n j i (n+2+(n+2)) δ) := by
  obtain ⟨i,hi⟩ := volume_cover M ε n j A hs
  have hn : 0 < population n := by unfold population; positivity
  refine ⟨i,?_⟩
  rw [div_mul_eq_mul_div,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left ((div_le_iff₀' hn).mpr hi) (sq_nonneg _)).trans ?_
  rw [sq,mul_assoc]
  have h₁ := volume_phase M hε hb hk hδ n j i A hA 0 (Or.inl rfl) (n+2) le_rfl
  rw [zero_add] at h₁
  have hb0 := hb.1
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
    (volume_phase M hε hb hk hδ n j i A hA (n+2) (Or.inr rfl) (n+2) le_rfl)

end ParticleReview.Shrinking
