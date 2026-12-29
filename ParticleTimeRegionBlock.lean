module

public import ParticleTimeRegionBudget
public import ParticleTimeVolumePrep
import all ParticleTimeVolumePrep
import all ParticleTimeFreeBlock
import all ParticleTimeFreePhase
import CutoffDynamics

/-! # Stopping, decreasing regional volume or setting a record outside

After two preparatory populations, the first strict improvement breaks
the tie. If it occurs outside the region, the count of outside records
increases. Inside the region it decreases the best volume or is charged
to a shell of width u. The estimate holds for any prefix event.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {ε δ u C : ℝ}

private def regionShell (S : Set (Point d)) (u : ℝ) (n l : ℕ) (i : Label n) : Set (Noise M.toSamplerData n) :=
  {ω | birth M.toSamplerData n ω (l+1) ∈ S ∧
    M.likelihood (live M.toSamplerData n ω l i) < M.likelihood (birth M.toSamplerData n ω (l+1)) ∧
    timeRegionVolume M S (live M.toSamplerData n ω l i) - u ≤ timeRegionVolume M S (birth M.toSamplerData n ω (l+1))}

private def regionGain (S : Set (Point d)) (δ u : ℝ) (n j m : ℕ) (A : Set (Noise M.toSamplerData n)) :
    Set (Noise M.toSamplerData n) :=
  let l := n+2+(n+2)+m+1
  A ∩ {ω | stopIndex M.toSamplerData n ω δ ≤ j+l ∨ regionBudget M S n ω (j+l) ≤ regionBudget M S n ω j - u}

private theorem region_exit {S : Set (Point d)} (hfin : volume S ≠ ⊤) (hu : u ≤ 1)
    (hε : ε ≤ 1/2) (n j k m : ℕ) (hk : k < m)
    (i : Label n) (A : Set (Noise M.toSamplerData n)) :
    let l := n+2+(n+2)+k
    A ∩ freeBlock M ε n j i l δ ⊆
      (regionGain M S δ u n j m A ∪ (A ∩ freeBlock M ε n j i (l+1) δ)) ∪
        ((A ∩ freeBlock M ε n j i l δ) ∩ regionShell M S u n (j+l) i) := by
  intro l ω h
  let D := M.toSamplerData
  let x := live D n ω (j+l) i
  let y := birth D n ω (j+l+1)
  obtain ⟨hi,_,ht⟩ := free_path M hε n i ω j l h.2.1.2 h.2.2
  have he := ht (Nat.le_add_right ..)
  by_cases hy : M.likelihood x < M.likelihood y
  · by_cases hd : y ∉ S ∨ timeRegionVolume M S y ≤ timeRegionVolume M S x - u
    · refine Or.inl (Or.inl ⟨h.1,Or.inr ?_⟩)
      have hl : j+l+1 ≤ j+(n+2+(n+2)+m+1) := by unfold l; omega
      refine ((regionBudget_anti M hfin n ω hl).trans
        (regionBudget_drop M hfin n ω (j+l) i hi hu hy hd)).trans ?_
      exact sub_le_sub (regionBudget_anti M hfin n ω (Nat.le_add_right j l)) le_rfl
    exact Or.inr ⟨h,not_not.mp (fun hn => hd (Or.inl hn)),hy,
      (lt_of_not_ge (fun hv => hd (Or.inr hv))).le⟩
  have hlo : M.likelihood x ≤ M.likelihood y := by
    let v := victim D (live D n ω (j+l)) (ω.2 (j+l)).1
    exact (he v).symm.le.trans (likelihood_deleted_le_birth D n ω (j+l))
  refine Or.inl (Or.inr ⟨h.1,?_⟩)
  rw [freeBlock_succ]
  refine ⟨h.2,?_⟩
  change freeBirth M ε n i ω j l
  unfold freeBirth freeTarget
  dsimp only
  rw [ite_eq_right (by unfold l; omega : ¬ l < n+2),ite_eq_left he]
  exact le_antisymm (le_of_not_gt hy) hlo

private theorem region_tie {S : Set (Point d)} (hfin : volume S ≠ ⊤) (hu' : u ≤ 1)
    (hε : ε ≤ 1/2) (hδ : 0 < δ) (hC : 0 < C) (hu : 0 < u)
    (n j m : ℕ) (hm : exp (-(m:ℝ) / population n) < δ/(1+δ)) (hm' : (m:ℝ) * (C * u) ≤ 1/2)
    (i : Label n) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hbirth : ∀ (p : ℕ) (B : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n p] B → (∀ ω ∈ B, wideBest M n i ω p) →
      (runLaw M.toSamplerData n).real (B ∩ regionShell M S u n p i) ≤
        C * u * (runLaw M.toSamplerData n).real B) :
    (runLaw M.toSamplerData n).real (A ∩ freeBlock M ε n j i (n+2+(n+2)) δ) / 2 ≤
      (runLaw M.toSamplerData n).real (regionGain M S δ u n j m A) := by
  let μ := runLaw M.toSamplerData n
  let G := regionGain M S δ u n j m A
  let E (k : ℕ) := A ∩ freeBlock M ε n j i (n+2+(n+2)+k) δ
  have hsub (k : ℕ) : E k ⊆ E 0 :=
    fun _ h => ⟨h.1,h.2.1,fun t ht => h.2.2 t (ht.trans_le (Nat.le_add_right ..))⟩
  have hstep (k : ℕ) (hk : k < m) :
      μ.real (G ∪ E k) ≤ μ.real (G ∪ E (k+1)) + C * u * μ.real (E 0) := by
    let l := n+2+(n+2)+k
    let F := E k ∩ regionShell M S u n (j+l) i
    have hf : μ.real F ≤ C * u * μ.real (E 0) := by
      refine (hbirth (j+l) (E k) (volume_block_measurable M hδ ε n j i A hA _) ?_).trans
        (mul_le_mul_of_nonneg_left (measureReal_mono (hsub k)) (by positivity))
      exact fun ω h => (free_path M hε n i ω j l h.2.1.2 h.2.2).1
    have hi : G ∪ E k ⊆ (G ∪ E (k+1)) ∪ F :=
      union_subset (fun _ h => Or.inl (Or.inl h)) (region_exit M hfin hu' hε n j k m hk i A)
    exact (measureReal_mono hi).trans ((measureReal_union_le ..).trans (add_le_add le_rfl hf))
  have hbound (k : ℕ) (hk : k ≤ m) :
      μ.real (E 0) ≤ μ.real (G ∪ E k) + k * (C*u) * μ.real (E 0) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,zero_mul,zero_mul,add_zero]
      exact measureReal_mono subset_union_right
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega),hstep k (by omega)]
  have hend : E m ⊆ G := by
    intro ω h
    refine ⟨h.1,Or.inl ?_⟩
    exact (free_stop_path M hε n i ω j m hδ hm h.2.1.2 h.2.2).trans
      (Nat.add_le_add_left (Nat.le_succ _) j)
  have h := hbound m le_rfl
  rw [union_eq_self_of_subset_right hend] at h
  change μ.real (E 0) / 2 ≤ μ.real G
  linarith only [h,mul_le_mul_of_nonneg_right hm' (measureReal_nonneg (μ := μ) (s := E 0))]

/-- The chance of stopping or reducing the regional budget in one block,
uniformly in the measurable event at the start of the block. -/
theorem time_region_block :
    ∃ b ∈ Ioc (0:ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ (S : Set (Point d)), MeasurableSet S → volume S ≠ ⊤ → ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ (u : ℝ), 0 < u → u ≤ 1 → (holdLength n δ:ℝ) * (C * u) ≤ 1/2 →
      ∀ (j : ℕ) (A : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n j] A →
      (∀ ω ∈ A, j < stopIndex M.toSamplerData n ω δ) →
      let l := n+2+(n+2)+holdLength n δ+1
      ((((n+2).factorial:ℝ)*(b/(2*population n))^(n+2))^2 / (2 * population n)) *
        (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (A ∩ {ω | stopIndex M.toSamplerData n ω δ ≤ j+l ∨
        regionBudget M S n ω (j+l) ≤ regionBudget M S n ω j - u}) := by
  obtain ⟨ε,b,hε,hb,hk⟩ := free_kernel_half M
  obtain ⟨C,hC,hc⟩ := time_region_birth M
  refine ⟨b,⟨hb.1,hb.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩,C,hC,?_⟩
  intro S hS hfin n δ hδ u hu hu' hm j A hA hs l
  obtain ⟨i,hi⟩ := time_volume_prep M hε hb hk hδ n j A hA hs
  refine le_trans ?_ (region_tie M hfin hu' hε hδ hC hu n j (holdLength n δ) (holdLength_spec n hδ) hm
    i A hA (fun p => hc S hS hfin u hu n p i))
  refine le_trans ?_ (div_le_div_of_nonneg_right hi two_pos.le)
  exact le_of_eq (by ring)

end ParticleReview.Shrinking
