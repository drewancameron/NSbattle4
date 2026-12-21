module

public import ParticleG3Decrement
import all ParticleFamilyCell

/-! # G3. Summing the absolute cell errors for a completed total

At every historical occurrence compare the signed decrement with a right
endpoint response and weighted mark. The physical cut appears only in the
ordered walk. Both terms incur a strip error from the deterministic cut.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {t C B : ℝ} {g : Point d → ℝ}

def totalCellError (t : ℝ) (g : Point d → ℝ) (n j : ℕ) (q : ℝ) (x : Point d) :=
  totalTail S t g (familyGrid n j) x - totalTail S t g (familyGrid n (j+1)) x -
    (1 / population n) * (cutTest M (r (familyGrid n j))
      (refreshProduct M S.moves q (totalCurve S t g (familyGrid n (j+1)))) x -
      cutTest M (r (familyGrid n j)) (fun y => r (familyGrid n (j+1)) * g y) x)

theorem totalCurve_abs_bound (hg : ∀ x, |g x| ≤ C) {s : ℝ} (hs : s ∈ Icc 0 t)
    (x : Point d) : |totalCurve S t g s x| ≤ totalTailBound t C := by
  have hc := (abs_nonneg _).trans (hg x)
  have ht := hs.1.trans hs.2
  refine (abs_totalCurve_le S hg hs.1 hs.2 x).trans ?_
  unfold totalTailBound
  linarith [show 0 ≤ C*Real.exp (2*t) by positivity,show 0 ≤ C*Real.exp (2*t)*t by positivity]

theorem weightedMark_bound (hb : ∀ x, |g x| ≤ C) {s : ℝ} (hs : 0 ≤ s) (x : Point d) :
    |r s * g x| ≤ C := by
  rw [abs_mul,abs_of_pos (show 0 < r s from Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))).trans
    (hb x)

theorem totalCellError_sum (ht : 0 ≤ t) (hg : Measurable g) (bg : ∀ x, |g x| ≤ C)
    (hBC : totalTailBound t C ≤ B) (n : ℕ) (q : ℕ → ℝ)
    {η : ℝ} (hη : 1 / population n ≤ η)
    (hq : ∀ j < completed n t, |q j - r (familyGrid n j)| ≤ η) (x : Point d) :
    (∑ j ∈ Finset.range (completed n t), |totalCellError S t g n j (q j) x|) ≤
      ((2 ^ S.moves.length - 1) * (2*B) + 2*B) * (2 * η / r t + 1 / population n)
        + t * (2*B) / population n := by
  let N := population n
  let K := completed n t
  let s := familyGrid n
  let U := totalCurve S t g
  let L (z : ℝ) := fun y => r z * g y
  have hN : 0 < N := by unfold N population; positivity
  have hC := (abs_nonneg _).trans (bg x)
  have hCB := (totalTailBound_ge ht hC).trans hBC
  have hB := hC.trans hCB
  have hL (z) (hz : 0 ≤ z) (y) : |L z y| ≤ B := (weightedMark_bound bg hz y).trans hCB
  have hmU (z) (hz : z ∈ Icc 0 t) : Measurable (U z) := measurable_totalCurve S hg hz.1 hz.2
  have hbU (z) (hz : z ∈ Icc 0 t) (y) : |U z y| ≤ B :=
    (totalCurve_abs_bound S bg hz y).trans hBC
  have hη' : 0 ≤ η := le_trans (by positivity : 0 ≤ 1/N) hη
  let G (v : ℝ) := totalTailStep S t g v x
  let z (j : ℕ) := cutTest M (r (s j)) (refreshProduct M S.moves (q j) (U (s (j+1)))) x -
    cutTest M (r (s j)) (L (s (j+1))) x
  have hs (j : ℕ) : s j < s (j+1) :=
    sub_pos.mp (by rw [show s = familyGrid n from rfl,familyGrid_step]; unfold population; positivity)
  have hex (j : ℕ) : ∃ y : ℝ, j < K → y ∈ Ioo (s j) (s (j+1)) ∧
      |totalCellError S t g n j (q j) x| ≤ 1/N*|G y - z j| := by
    by_cases hj : j < K
    · obtain ⟨hi,he⟩ := totalTail_cell S hg bg (familyGrid_mem ht hj.le).1 (hs j).le (familyGrid_mem ht hj).2 x
      obtain ⟨y,hy,hv⟩ := cell_sample (hs j) hi (z j)
      refine ⟨y,fun _ => ⟨hy,?_⟩⟩
      rw [totalCellError,he]
      dsimp only [s] at hv
      rw [familyGrid_step] at hv
      exact hv
    · exact ⟨0,fun hj' => (hj hj').elim⟩
  choose v hv using hex
  have hv' (j : ℕ) (hj : j < K) : v j ∈ Icc 0 t :=
    ⟨(familyGrid_mem ht hj.le).1.trans (hv j hj).1.1.le,
      (hv j hj).1.2.le.trans (familyGrid_mem ht hj).2⟩
  have hv₁ (j : ℕ) (hj : j < K) : |r (v j) - r (s j)| ≤ η := by
    apply (r_lipschitz (hv' j hj).1 (familyGrid_mem ht hj.le).1).trans
    rw [abs_of_nonneg (sub_nonneg.mpr (hv j hj).1.1.le)]
    exact (sub_le_sub (hv j hj).1.2.le le_rfl).trans
      ((familyGrid_step n j).trans_le hη)
  let F (j : ℕ) := U (s (min (j+1) K))
  have hm (j) : Measurable (F j) := hmU _ (familyGrid_mem ht (min_le_right _ K))
  have hb (j) : ∀ y, |F j y| ≤ B := hbU _ (familyGrid_mem ht (min_le_right _ K))
  let D (j : ℕ) := |refreshProduct M S.moves (r (v j)) (F j) x -
    refreshProduct M S.moves (q j) (F j) x|
  let I (j : ℕ) := if |M.mass x-r (s j)| ≤ η then B else 0
  have hI : (∑ j ∈ Finset.range K, I j) ≤ stripBound n t η * B := by
    simp only [I,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (stripVisits_card_le n ht hη' (M.mass x)) hB
  have hD : (∑ j ∈ Finset.range K, D j) ≤
      (2 ^ S.moves.length - 1) * (2*B) * stripBound n t η :=
    summed_refresh_change M S.moves S.markov_moves n ht hη' _ q hv₁ hq hm hb x
  have hp (j) (hj : j < K) : |G (v j) - z j| ≤ (2*B) * (1/N) + D j + 2*I j := by
    have he : U (s (j+1)) = F j := by simp [F,min_eq_left (Nat.succ_le_of_lt hj)]
    have hl : |v j - s (j+1)| ≤ 1/N := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hv j hj).1.2.le)]
      exact (sub_le_sub_left (hv j hj).1.1.le _).trans_eq (familyGrid_step n j)
    have hd (y) : |U (v j) y - F j y| ≤ B*(1/N) := by
      rw [← he]
      refine (abs_totalCurve_sub_le S hg bg (hv' j hj) (familyGrid_mem ht hj) y).trans ?_
      exact mul_le_mul (le_trans (by unfold totalTailBound; linarith) hBC) hl (abs_nonneg _) hB
    have hL' : |cutTest M (r (v j)) (L (v j)) x -
        cutTest M (r (s j)) (L (s (j+1))) x| ≤ B * (1/N) + I j := by
      apply (cell_cut (hv₁ j hj) (hL _ (hv' j hj).1) (hL _ (familyGrid_mem ht hj).1) x).trans
      refine add_le_add ?_ le_rfl
      unfold L
      rw [← sub_mul,abs_mul,mul_comm]
      exact mul_le_mul ((bg x).trans hCB)
        ((r_lipschitz (hv' j hj).1 (familyGrid_mem ht hj).1).trans hl) (abs_nonneg _) hB
    unfold G z totalTailStep supportedStep
    change |(_ - cutTest M (r (v j)) (L (v j)) x) -
      (cutTest M (r (s j)) (refreshProduct M S.moves (q j) (U (s (j+1)))) x - _)| ≤ _
    rw [he,sub_sub_sub_comm]
    refine (abs_sub ..).trans ((add_le_add
      (show |cutTest M (r (v j)) (refreshProduct M S.moves (r (v j)) (U (v j))) x -
          cutTest M (r (s j)) (refreshProduct M S.moves (q j) (F j)) x| ≤
          B * (1/N) + D j + I j from ?_) hL').trans_eq (by ring))
    apply (cell_cut (hv₁ j hj) (abs_refreshProduct_le M S.moves S.markov_moves _
      (hbU _ (hv' j hj))) (abs_refreshProduct_le M S.moves S.markov_moves _ (hb j)) x).trans
    refine add_le_add ((abs_sub_le _ (refreshProduct M S.moves (r (v j)) (F j) x) _).trans
      (add_le_add ?_ le_rfl)) le_rfl
    exact refresh_uniform S (hmU _ (hv' j hj)) (hm j) (hbU _ (hv' j hj)) (hb j) hd _ x
  refine (Finset.sum_le_sum (s := Finset.range K) fun j hj => ((hv j (Finset.mem_range.mp hj)).2.trans
    (mul_le_mul_of_nonneg_left (hp j (Finset.mem_range.mp hj)) (by positivity)))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hk : (K:ℝ) ≤ N*t := Nat.floor_le (mul_nonneg hN.le ht)
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (2*B)*(1/N))) hD)
    (mul_le_mul_of_nonneg_left hI (by norm_num : (0:ℝ) ≤ 2))) (by positivity : 0 ≤ 1/N)).trans_eq
  have hr : 0 < r t := Real.exp_pos _
  unfold stripBound
  unfold N at *
  field_simp
  ring

/-- This estimate does not require adaptedness of the weights. -/
theorem small_weighted_totalCell (hrev : S.Reversible) (ht : 0 ≤ t) (hg : Measurable g)
    (bg : ∀ x, |g x| ≤ C) (hBC : totalTailBound t C ≤ B)
    (W : ∀ n, ℕ → Label n → Noise M.toSamplerData n → ℝ)
    (bW : ∀ n k, k < completed n t → ∀ a ω, |W n k a ω| ≤ B * familyRecordCount S n k a ω) :
    FamilySmall M (fun n ω => (∑ j ∈ Finset.range (completed n t),
      ∑ a, W n j a ω * familyRecord S n j a ω
        (totalCellError S t g n j (S.currentMass n ω j))) / population n) := by
  let R := (2 ^ S.moves.length - 1) * (2*B) + 2*B
  have hB := ((abs_nonneg _).trans (bg 0)).trans ((totalTailBound_ge ht ((abs_nonneg _).trans (bg 0))).trans hBC)
  apply ((familySmall_envelope S hrev ht (B*R*(2/r t))).add
    (familySmall_mesh S ht (B*(R+t*(2*B))))).mono
  intro n ω
  let K := completed n t
  let N := population n
  let D a := familyRecordCount S n K a ω
  let η := familyRadius S t n ω
  let A := R * (2*η/r t + 1/N) + t*(2*B)/N
  let F j := totalCellError S t g n j (S.currentMass n ω j)
  have hN : 0 < N := by unfold N population; positivity
  have hF (x) : (∑ j ∈ Finset.range K, |F j x|) ≤ A :=
    totalCellError_sum S ht hg bg hBC n (S.currentMass n ω) (familyRadius_mesh S ht n ω)
      (familyRadius_cut S ht n ω) x
  have hb (a : Label n) :
      |∑ j ∈ Finset.range K, W n j a ω * familyRecord S n j a ω (F j)| ≤
        (B*A) * D a^2 := by
    have hd : 0 ≤ D a := zero_le_one.trans (familyRecordCount_bounds ..).1
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ j ∈ Finset.range K, B * D a * |familyRecord S n j a ω (F j)| := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul]
        have hj' := Finset.mem_range.mp hj
        exact mul_le_mul_of_nonneg_right ((bW n j hj' a ω).trans
          (mul_le_mul_of_nonneg_left (familyRecordCount_mono S n a ω hj'.le) hB)) (abs_nonneg _)
      _ ≤ B * D a * (A * D a) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (familyRecord_sum_bound S n K a ω F hF) (by positivity)
      _ = _ := by ring
  rw [Finset.sum_comm,abs_div,abs_of_pos hN]
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun a _ => hb a)) hN.le).trans_eq
  rw [← Finset.mul_sum]
  change B*A * (∑ a, D a^2) / N =
    B*R*(2/r t)*η*((∑ a, D a^2)/N) + B*(R+t*(2*B))/N*((∑ a, D a^2)/N)
  unfold A
  ring

end ParticleReview
