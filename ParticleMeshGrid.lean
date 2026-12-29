module

public import ParticleMeshRank
public import ParticleMeshHitTransfer

/-! # Recovering a rank moment from finitely many strict totals

Use a grid in the powered rank. Each label pays one mesh width for
each threshold it reaches, including equality. The rounding error of
the average is at most one width on every stream below the cap. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {p h : ℝ}

def meshLevel (p h : ℝ) (i : ℕ) : ℝ := (((i:ℝ)+1)*h)^(p⁻¹)

/-- The denominator u may be the actual scaled weight or its limit. -/
def meshGrid (p h : ℝ) (m : ℕ) (u : ℝ) (Y : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, h * (1 - min 1 (Y (meshLevel p h i) / u))

private theorem grid_round (hh : 0 ≤ h) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    let s := ∑ i ∈ Finset.range m, if x < ((i:ℝ)+1)*h then (0:ℝ) else h
    s ≤ min x (m*h) ∧ min x (m*h) ≤ s + h := by
  induction m with
  | zero => simp [min_eq_right hx,hh]
  | succ m ih =>
    dsimp only at *
    by_cases hu : (m:ℝ)*h ≤ x
    · have hs : (∑ i ∈ Finset.range m, if x < ((i:ℝ)+1)*h then (0:ℝ) else h) = m*h := by
        calc
          _ = ∑ _i ∈ Finset.range m, h := by
            apply Finset.sum_congr rfl
            intro i hi
            have he : (i:ℝ)+1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
            exact ite_eq_right ((mul_le_mul_of_nonneg_right he hh).trans hu).not_gt
          _ = _ := by simp
      rw [Finset.sum_range_succ,Nat.cast_succ,hs]
      split
      next ht => rw [min_eq_left ht.le]; constructor <;> linarith
      next ht => rw [min_eq_right (le_of_not_gt ht)]; constructor <;> linarith
    · have ht : x < ((m:ℝ)+1)*h := by linarith
      rw [Finset.sum_range_succ,Nat.cast_succ,ite_eq_left ht,add_zero,min_eq_left ht.le]
      rwa [min_eq_left (le_of_not_ge hu)] at ih

theorem meshTotal_nonneg (M : Model d) (a : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) : 0 ≤ meshTotal M a n ω k := by
  have hn : 0 < population n := by unfold population; positivity
  exact mul_nonneg hn.le (add_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (eventWeight_succ_pos ..).le (rankMark_nonneg ..))
      (mul_nonneg (Real.exp_nonneg _) (div_nonneg
        (Finset.sum_nonneg fun _ _ => rankMark_nonneg ..) hn.le)))

theorem measurable_meshTotal (M : Model d) (a : ℝ) (n k : ℕ) :
    Measurable (fun ω => meshTotal M a n ω k) :=
  (measurable_gridTotal (.gaussian M) (rankMark_measurable M _) n k).const_mul _

theorem meshGrid_error (M : Model d) (hp : 0 < p) (hh : 0 ≤ h) (m n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ)
    (hq : (population n * currentMass M n ω k)^p ≤ m*h) :
    let G := meshGrid p h m (population n * remainingWeight n k)
      (fun a => meshTotal M a n ω k)
    G ≤ meshMoment M p n ω k ∧ meshMoment M p n ω k ≤ G + h := by
  intro G
  let N := population n
  let X := live M.toSamplerData n ω k
  let y (j : Label n) := (N * M.mass (X j))^p
  let f (i : ℕ) (j : Label n) := if y j < ((i:ℝ)+1)*h then (0:ℝ) else h
  have hn : 0 < N := by unfold N population; positivity
  have hstep (i : ℕ) (j : Label n) :
      f i j = h * (1 - rankMark M (meshLevel p h i / N) (X j)) := by
    have hz : 0 ≤ N * M.mass (X j) := mul_nonneg hn.le ENNReal.toReal_nonneg
    have hu : 0 ≤ ((i:ℝ)+1)*h := by positivity
    have he : M.mass (X j) < meshLevel p h i / N ↔ y j < ((i:ℝ)+1)*h := by
      rw [lt_div_iff₀' hn,meshLevel,← rpow_lt_rpow_iff hz (rpow_nonneg hu _) hp,
        rpow_inv_rpow hu hp.ne']
    simp only [f,rankMark,cutTest,he]
    split <;> simp
  have he : G = (∑ j, ∑ i ∈ Finset.range m, f i j) / N := by
    rw [Finset.sum_comm,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← (meshTotal_bridge M (meshLevel p h i) n ω k).2]
    simp_rw [hstep,← Finset.mul_sum,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_ofNat,mul_one,liveMean,N,population,X]
    field_simp
  have hs (j : Label n) :
      (∑ i ∈ Finset.range m, f i j) ≤ y j ∧ y j ≤ (∑ i ∈ Finset.range m, f i j) + h := by
    have hm := (RefreshSchedule.gaussian M).mass_live_le_currentMass n ω k j
    rw [RefreshSchedule.gaussian_currentMass,RefreshSchedule.gaussian_live] at hm
    have hz : 0 ≤ N * M.mass (X j) := mul_nonneg hn.le ENNReal.toReal_nonneg
    have hb : y j ≤ m*h := (rpow_le_rpow hz (mul_le_mul_of_nonneg_left hm hn.le) hp.le).trans hq
    have hr := grid_round hh (rpow_nonneg hz p) m
    dsimp only at hr
    rw [min_eq_left hb] at hr
    exact hr
  rw [he]
  refine ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => (hs j).1) hn.le,?_⟩
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ)
    fun j _ => (hs j).2) hn.le).trans_eq ?_
  rw [Finset.sum_add_distrib,add_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Label,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat]
  rw [show (n:ℝ)+2 = N from rfl,mul_div_cancel_left₀ _ hn.ne']

end ParticleReview.Shrinking
