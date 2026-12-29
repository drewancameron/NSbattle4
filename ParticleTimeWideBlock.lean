module

public import ParticleTimeWideStep
public import ParticleTimeWidePath
public import ParticleTimeHoldPathSurvival

/-! # Geometric survival bound for every Gaussian model

Among paths still running at the beginning of the block, at least a
fraction 1/N have a common label attaining the highest likelihood.
Charge one extra step for that choice. The preparatory births may move
even when the prior density offers no uniform chance of rejection.
After agreement every seed is useful, so the final m births have a
lower bound that does not charge for selecting a particular label.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {ε b δ : ℝ}

private def wideBlock (ε : ℝ) (n j : ℕ) (i : Label n) (l : ℕ) (δ : ℝ) :
    Set (Noise M.toSamplerData n) :=
  {ω | (j < stopIndex M.toSamplerData n ω δ ∧ wideBest M n i ω j) ∧
    ∀ k < l, wideBirth M ε n i ω (j+k)}

private theorem wideBlock_succ (n j : ℕ) (i : Label n) (l : ℕ) :
    wideBlock M ε n j i (l+1) δ = wideBlock M ε n j i l δ ∩
      {ω | wideBirth M ε n i ω (j+l)} := by
  ext ω
  exact ⟨fun h => ⟨⟨h.1,fun k hk => h.2 k (Nat.lt_succ_of_lt hk)⟩,h.2 l l.lt_succ_self⟩,
    fun h => ⟨h.1.1,fun k hk => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h'|rfl
      · exact h.1.2 k h'
      · exact h.2⟩⟩

private theorem wideBlock_measurable (hδ : 0 < δ) (ε : ℝ) (n j : ℕ) (i : Label n) (l : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n (j+l)] (wideBlock M ε n j i l δ) := by
  induction l with
  | zero =>
    simpa [wideBlock, Set.inter_def] using
      (time_hold_survival_measurable M n j hδ).inter (measurable_wideBest M n i j)
  | succ l ih =>
    rw [wideBlock_succ,← Nat.add_assoc]
    exact ((completedFiltration M.toSamplerData n).mono (Nat.le_succ _) _ ih).inter
      (measurable_wideBirth M ε n i (j+l))

private theorem wideBlock_best (hε : ε ≤ 1/2) (n j : ℕ) (i : Label n) (l : ℕ) :
    ∀ ω ∈ wideBlock M ε n j i l δ, wideBest M n i ω (j+l) := by
  induction l with
  | zero => exact fun _ h => h.1.2
  | succ l ih =>
    rw [wideBlock_succ, ← Nat.add_assoc]
    exact fun ω h => wide_best_succ M hε n i ω (j+l) (ih ω h.1) h.2

private theorem wideBlock_cover (ε δ : ℝ) (n j : ℕ) :
    ∃ i : Label n, (runLaw M.toSamplerData n).real {ω | j < stopIndex M.toSamplerData n ω δ} ≤
      population n * (runLaw M.toSamplerData n).real (wideBlock M ε n j i 0 δ) := by
  let μ := runLaw M.toSamplerData n
  let A := fun i => wideBlock M ε n j i 0 δ
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => μ.real (A i)) Finset.univ_nonempty
  have hs : {ω | j < stopIndex M.toSamplerData n ω δ} ⊆ ⋃ i, A i := by
    intro ω h
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a => M.likelihood (live M.toSamplerData n ω j a))
    exact mem_iUnion.mpr ⟨a,⟨h,ha.symm⟩,fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  refine ⟨i,(measureReal_mono hs).trans ((measureReal_iUnion_fintype_le A).trans ?_)⟩
  exact (Finset.sum_le_sum hi).trans_eq (by simp [Label, population, A, μ])

theorem time_wide_base (hb : b ∈ Ioc (0:ℝ) 1) (n m : ℕ) :
    1 - (b / population n)^(n+2+(n+2)+1)*b^m ∈ Ico (0:ℝ) 1 := by
  obtain ⟨hp,hu⟩ := hb
  have hn : 0 < population n := by unfold population; positivity
  have hx : b / population n ≤ 1 := (div_le_one hn).mpr
    (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hu)).trans
    (pow_le_one₀ (by positivity) hx)),sub_lt_self _ (by positivity)⟩

theorem time_wide_weaken (hb : b ∈ Ioc (0:ℝ) 1) (n m j : ℕ) :
    (1 - (b / population n)^(n+2+(n+2)+1)*b^m)^j ≤
      (1 - (b / (2*population n))^(n+2+(n+2)+m+1))^j := by
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb0 := hb.1
  have hn0 := zero_lt_one.trans_le hn
  apply pow_le_pow_left₀ (time_wide_base hb n m).1 _ j
  apply sub_le_sub_left
  rw [show n+2+(n+2)+m+1 = n+2+(n+2)+1+m by omega,pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hb0.le hn0 (by linarith)) _)
    (pow_le_pow_left₀ (by positivity) (div_le_self hb0.le (by linarith)) _)
    (by positivity) (by positivity)

variable (hε : ε ≤ 1/2) (hb : b ∈ Ioc (0:ℝ) 1) (hk : WideKernel M ε b) (hδ : 0 < δ)
include hε hb hk hδ

private theorem wideBlock_prob (n j : ℕ) (i : Label n) (l : ℕ) :
    (b / population n)^l * (runLaw M.toSamplerData n).real (wideBlock M ε n j i 0 δ) ≤
      (runLaw M.toSamplerData n).real (wideBlock M ε n j i l δ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [wideBlock_succ,pow_succ',mul_assoc]
    have hb0 := hb.1
    exact (mul_le_mul_of_nonneg_left ih (by unfold population; positivity)).trans
      (wide_step M hε hb0 hk n (j+l) i _ (wideBlock_measurable M hδ ε n j i l)
        (wideBlock_best M hε n j i l))

private theorem wideBlock_ties (n j : ℕ) (i : Label n) (m : ℕ) :
    b^m * (b / population n)^(n+2+(n+2)) *
      (runLaw M.toSamplerData n).real (wideBlock M ε n j i 0 δ) ≤
      (runLaw M.toSamplerData n).real (wideBlock M ε n j i (n+2+(n+2)+m) δ) := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    exact wideBlock_prob M hε hb hk hδ n j i _
  | succ m ih =>
    rw [← Nat.add_assoc _ m 1,wideBlock_succ,pow_succ',mul_assoc b,mul_assoc b]
    refine (mul_le_mul_of_nonneg_left ih hb.1.le).trans
      (wide_step_tie M hε hb.1 hk n (j+(n+2+(n+2)+m)) i _
        (wideBlock_measurable M hδ ε n j i _) ?_)
    exact fun ω h => wide_all_best M hε n i ω j _ h.1.2 h.2 (Nat.le_add_right ..)

theorem time_wide_geometric (n m : ℕ)
    (hm : exp (-(m:ℝ) / population n) < δ/(1+δ)) (j : ℕ) :
    (runLaw M.toSamplerData n).real {ω | j*(n+2+(n+2)+m+1) < stopIndex M.toSamplerData n ω δ} ≤
      (1 - (b / population n)^(n+2+(n+2)+1)*b^m)^j := by
  induction j with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ j ih =>
    let l := n+2+(n+2)+m
    let J := j*(l+1)
    let μ := runLaw M.toSamplerData n
    let A (k : ℕ) := {ω | k < stopIndex M.toSamplerData n ω δ}
    obtain ⟨i,hi⟩ := wideBlock_cover M ε δ n J
    have hd : Disjoint (A (J+(l+1))) (wideBlock M ε n J i l δ) := by
      refine disjoint_left.mpr fun ω h g => ?_
      have hu := wide_stop_path M hε n i ω J m hδ hm g.1.2 g.2
      exact (not_lt_of_ge (hu.trans (Nat.add_le_add_left (Nat.le_succ l) J))) h
    have hs : A (J+(l+1)) ∪ wideBlock M ε n J i l δ ⊆ A J := union_subset
      (fun _ h => lt_of_le_of_lt (Nat.le_add_right ..) h) (fun _ h => h.1.1)
    have h := measureReal_mono (μ := μ) hs
    rw [measureReal_union hd ((completedFiltration M.toSamplerData n).le _ _
      (wideBlock_measurable M hδ ε n J i l))] at h
    rw [Nat.succ_mul,pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (time_wide_base hb n m).1)
    change μ.real (A (J+(l+1))) ≤ (1-(b/population n)^(n+2+(n+2)+1)*b^m)*μ.real (A J)
    have hp : (b/population n)^(n+2+(n+2)+1)*b^m * μ.real (A J) ≤
        μ.real (wideBlock M ε n J i l δ) := by
      have hn : 0 < population n := by unfold population; positivity
      have hb0 := hb.1
      refine le_trans ?_ (wideBlock_ties M hε hb hk hδ n J i m)
      rw [mul_comm _ (b^m),pow_succ,← mul_assoc,mul_assoc _ (b/population n)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ b/population n)).trans ?_
      rw [← mul_assoc,div_mul_cancel₀ _ hn.ne']
      exact mul_le_of_le_one_left measureReal_nonneg hb.2
    linarith only [h,hp]

end ParticleReview.Shrinking
