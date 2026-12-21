module

public import ParticleG4Drift

/-! # G4. Fractional terminal cells

Stop each family record at its own completed event index. Advancing each of
the two tests through its last partial cell costs at most one mesh width
times the common Lipschitz bound, for every historical occurrence.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t u B : ℝ} {U V : ℝ → Point d → ℝ}

private theorem endpoint_record (b : ℕ → ℕ) (h : FamilyCurve S t U B) {H : ℝ} (ht : t ≤ H)
    (n : ℕ) (ω : Noise M.toSamplerData n) (a : Label n) :
    let k := completed n t
    let D := resetRecordCount S n (b n) (completed n H) a ω
    let R s := resetRecord S n (b n) k a ω (U s)
    |R t| ≤ B*D ∧ |R (familyGrid n k)| ≤ B*D ∧
      |R t - R (familyGrid n k)| ≤ B/population n*D := by
  intro k D R
  have hN : 0 < population n := by unfold population; positivity
  have hB := h.pos
  have hg := familyGrid_mem (n := n) h.time (le_refl k)
  have hd : resetRecordCount S n (b n) k a ω ≤ D := resetRecordCount_mono S n (b n) a ω
    (Nat.floor_mono (mul_le_mul_of_nonneg_left ht hN.le))
  have hb (s) (hs : s ∈ Icc 0 t) := (resetRecord_bound S n (b n) k a ω (h.bound s hs)).trans
    (mul_le_mul_of_nonneg_left hd hB)
  refine ⟨hb t ⟨h.time,le_rfl⟩,hb _ hg,?_⟩
  have hmesh : t - familyGrid n k ≤ 1 / population n := by
    rw [familyGrid,sub_div' hN.ne',div_le_div_iff_of_pos_right hN,mul_comm t]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  unfold R
  rw [← resetRecord_sub]
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ B/population n))
  apply resetRecord_bound
  intro x
  apply (h.lip t ⟨h.time,le_rfl⟩ _ hg x).trans
  rw [abs_of_nonneg (sub_nonneg.mpr hg.2)]
  exact (mul_le_mul_of_nonneg_left hmesh hB).trans_eq (mul_one_div _ _)

theorem resetEndpoint_small (b : ℕ → ℕ) (h : FamilyCurve S t U B) (g : FamilyCurve S u V B) :
    FamilySmall M (fun n ω => ((∑ a, resetRecord S n (b n) (completed n t) a ω (U t) *
      resetRecord S n (b n) (completed n u) a ω (V u)) -
      (∑ a, resetRecord S n (b n) (completed n t) a ω (U (familyGrid n (completed n t))) *
        resetRecord S n (b n) (completed n u) a ω (V (familyGrid n (completed n u))))) / population n) := by
  apply (resetSmall_mesh S (h.time.trans (le_max_left t u)) b (2*B^2)).mono
  intro n ω
  let D a := resetRecordCount S n (b n) (completed n (max t u)) a ω
  let X a s := resetRecord S n (b n) (completed n t) a ω (U s)
  let Y a s := resetRecord S n (b n) (completed n u) a ω (V s)
  let s := familyGrid n (completed n t)
  let v := familyGrid n (completed n u)
  have hN : 0 < population n := by unfold population; positivity
  have hB := h.pos
  have hb a : |X a t * Y a u - X a s * Y a v| ≤ 2*B^2 / population n * D a^2 := by
    obtain ⟨_,hX,hx⟩ := endpoint_record S b h (le_max_left t u) n ω a
    obtain ⟨hY,_,hy⟩ := endpoint_record S b g (le_max_right t u) n ω a
    rw [show X a t * Y a u - X a s * Y a v =
        (X a t - X a s)*Y a u + X a s*(Y a u - Y a v) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul hx hY (abs_nonneg _) ((abs_nonneg _).trans hx))
      (mul_le_mul hX hy (abs_nonneg _) ((abs_nonneg _).trans hX))).trans_eq (by unfold D; ring)
  rw [abs_div,abs_of_pos hN,← Finset.sum_sub_distrib]
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun a _ => hb a)) hN.le).trans_eq
  rw [← Finset.mul_sum,mul_div_assoc]
  rfl

end ParticleReview
