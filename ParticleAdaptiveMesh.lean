module

public import ParticleAdaptiveWords
public import ParticleAdaptiveClip
public import ParticleAdaptiveVariation

/-! # Finite parameter grids for a clipped Gaussian walk

The grid points are representatives of occupied cells in the matrix
interval. This keeps positive definiteness and both spectral constraints
even when one endpoint coincides with the other.
-/

@[expose] public section
noncomputable section
open Set NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview

/-- Quantize coordinates in a finite-dimensional space and stay inside
the given set. Empty cells may use any fixed member. -/
theorem boundedSet_mesh {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : s.Nonempty) {C : ℝ}
    (hb : ∀ x ∈ s, ‖x‖ ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ G : ∀ j : ℕ, (Fin (Module.finrank ℝ E) → Fin (j+1)) → s,
      ∀ (j : ℕ) (x : s), ∃ i, ‖x.val - (G j i).val‖ ≤ K * Real.sqrt (1 / ((j:ℝ)+1)) := by
  classical
  let r := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin r → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let R := ‖e.toContinuousLinearMap‖ * |C| + 1
  have hR : 0 < R := by unfold R; positivity
  have hR' : 0 < 2 * R := by positivity
  have he (x : s) (i : Fin r) : |e x.val i| ≤ R := by
    have hi : ‖e x.val‖ ≤ ‖e.toContinuousLinearMap‖ * ‖x.val‖ :=
      e.toContinuousLinearMap.le_opNorm _
    refine (norm_le_pi_norm (e x.val) i).trans (hi.trans ?_)
    exact (mul_le_mul_of_nonneg_left ((hb _ x.property).trans (le_abs_self C))
      (norm_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)
  let q (x : s) (i : Fin r) : Icc (0:ℝ) 1 :=
    ⟨(e x.val i + R) / (2*R), div_nonneg (by linarith [(abs_le.mp (he x i)).1]) hR'.le,
      (div_le_one hR').mpr (by linarith [(abs_le.mp (he x i)).2])⟩
  let cell (j : ℕ) (x : s) (i : Fin r) := wordGridCell j (q x i)
  obtain ⟨x₀,h₀⟩ := hs
  let G (j : ℕ) (a : Fin r → Fin (j+1)) : s :=
    if h : ∃ x : s, cell j x = a then h.choose else ⟨x₀,h₀⟩
  have hG (j : ℕ) (x : s) : cell j (G j (cell j x)) = cell j x := by
    have hp : ∃ y : s, cell j y = cell j x := ⟨x,rfl⟩
    rw [show G j (cell j x) = hp.choose by unfold G; exact dite_eq_left hp]
    exact hp.choose_spec
  refine ⟨‖e.symm.toContinuousLinearMap‖ * (2*R),by positivity,G,fun j x => ⟨cell j x,?_⟩⟩
  let y := G j (cell j x)
  have hq (i : Fin r) : |(q x i).val - (q y i).val| ≤ 1 / ((j:ℝ)+1) := by
    have hc : wordGridCell j (q y i) = wordGridCell j (q x i) := congrFun (hG j x) i
    have hx := wordGrid_covers j (q x i)
    have hy := wordGrid_covers j (q y i)
    rw [hc] at hy
    rw [← wordGrid_width j (wordGridCell j (q x i))]
    exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have hnorm : ‖e (x.val-y.val)‖ ≤ 2*R * (1 / ((j:ℝ)+1)) := by
    rw [map_sub]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have h := hq i
    dsimp only [q] at h
    rw [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos hR',div_le_iff₀ hR',mul_comm] at h
    exact h
  have hr : 1 / ((j:ℝ)+1) ≤ Real.sqrt (1 / ((j:ℝ)+1)) := by
    have hu : 1 / ((j:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right (by positivity) hu)
  have h := e.symm.toContinuousLinearMap.le_opNorm (e (x.val-y.val))
  change ‖e.symm (e (x.val-y.val))‖ ≤ _ at h
  rw [e.symm_apply_apply] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left
    (hnorm.trans (mul_le_mul_of_nonneg_left hr hR'.le)) (norm_nonneg _))

variable {d : ℕ} {m C : ℝ}

abbrev covarianceInterval (d : ℕ) (m C : ℝ) :=
  Icc (m • (1 : Matrix (Fin d) (Fin d) ℝ)) (C • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem covarianceInterval_norm (hm : 0 < m) (hmC : m ≤ C)
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : B ∈ covarianceInterval d m C) : ‖B‖ ≤ C := by
  have hpos := posDef_of_scalar_lower hm hB.1
  have hs := hpos.isHermitian.isSelfAdjoint
  have hu := hB.2
  rw [← Algebra.algebraMap_eq_smul_one,le_algebraMap_iff_spectrum_le hs] at hu
  rw [← cfc_id' ℝ B hs]
  exact norm_cfc_le (hm.le.trans hmC) (fun x hx =>
    (Real.norm_of_nonneg (spectrum_nonneg_of_nonneg hpos.posSemidef.nonneg hx)).trans_le (hu x hx))

theorem covarianceInterval_compact (d : ℕ) (hm : 0 < m) (hmC : m ≤ C) :
    IsCompact (covarianceInterval d m C) :=
  (isCompact_closedBall 0 C).of_isClosed_subset isClosed_Icc
    (fun B hB => mem_closedBall_zero_iff.mpr (covarianceInterval_norm hm hmC B hB))

/-- A representative in the spectral interval at every matrix grid index. -/
theorem covarianceInterval_mesh (d : ℕ) (hm : 0 < m) (hmC : m ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∃ G : ∀ j : ℕ, (Fin (d*d) → Fin (j+1)) → covarianceInterval d m C,
      ∀ (j : ℕ) (B : covarianceInterval d m C), ∃ i,
        ‖B.val - (G j i).val‖ ≤ K * Real.sqrt (1 / ((j:ℝ)+1)) := by
  have hs : (covarianceInterval d m C).Nonempty :=
    nonempty_Icc.mpr (smul_le_smul_of_nonneg_right hmC zero_le_one)
  have hr : Module.finrank ℝ (Matrix (Fin d) (Fin d) ℝ) = d*d :=
    (Module.finrank_matrix ℝ ℝ (Fin d) (Fin d)).trans (by simp)
  rw [← hr]
  exact boundedSet_mesh hs (covarianceInterval_norm hm hmC)

/-- The entire T-attempt Gaussian family on the spectral interval, with
a deterministic net uniform over the cut and unit Borel terminal tests. -/
def gaussianWalkFamily (M : Model d) (hm : 0 < m) (hmC : m ≤ C) :
    WalkFamily M (covarianceInterval d m C) where
  schedule p := gaussianSchedule M p.val
  reversible p := gaussianSchedule_reversible M p.val
  rank := d*d
  K := (gaussianProduct_lipschitz M hm hmC).choose * (covarianceInterval_mesh d hm hmC).choose
  K_nonneg := mul_nonneg (gaussianProduct_lipschitz M hm hmC).choose_spec.1.le
    (covarianceInterval_mesh d hm hmC).choose_spec.1
  net := (covarianceInterval_mesh d hm hmC).choose_spec.2.choose
  approx := by
    intro j p
    obtain ⟨i,hi⟩ := (covarianceInterval_mesh d hm hmC).choose_spec.2.choose_spec j p
    refine ⟨i,fun a f hf hb x => ?_⟩
    let q := (covarianceInterval_mesh d hm hmC).choose_spec.2.choose j i
    have h := (gaussianProduct_lipschitz M hm hmC).choose_spec
    rw [mul_assoc]
    exact (h.2 p.val p.property q.val q.property a f hf hb x).trans
      (mul_le_mul_of_nonneg_left hi h.1.le)

theorem gaussianWalkFamily_schedule (M : Model d) (hm : 0 < m) (hmC : m ≤ C)
    (p : covarianceInterval d m C) :
    (gaussianWalkFamily M hm hmC).schedule p = gaussianSchedule M p.val := rfl

end ParticleReview
