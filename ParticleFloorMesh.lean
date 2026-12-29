module

public import ParticleAdaptiveMesh

/-! # Polynomial grids on an unbounded parameter set

Use a mesh on the unit ball after scaling down by the growing radius.
One more coordinate distinguishes the outer region. Representatives
of occupied cells stay in the original set, including in that region. -/

@[expose] public section
noncomputable section
namespace ParticleReview

theorem floorSet_mesh {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : s.Nonempty) (n : ℕ) :
    ∃ r : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∃ G : ∀ j : ℕ, (Fin r → Fin (j+1)) → s,
      ∀ (j : ℕ) (x : s), ∃ i, j = 0 ∨
        ‖x.val - (G j i).val‖ ≤ K * Real.sqrt (1 / ((j:ℝ)+1)) ∨
        ((j:ℝ)+1)^n < ‖x.val‖ ∧ ((j:ℝ)+1)^n < ‖(G j i).val‖ := by
  classical
  let D := {x : E | ‖x‖ ≤ 1}
  obtain ⟨L,hL,A,hA⟩ := boundedSet_mesh (s := D) ⟨0,by simp [D]⟩ (C := 1) (fun _ h => h)
  let k := 2*n+1
  let r := Module.finrank ℝ E
  let R (j : ℕ) := ((j:ℝ)+1)^n
  have hR (j) : 0 < R j := by unfold R; positivity
  let t (j : ℕ) := (j+1)^k - 1
  have ht (j) : t j + 1 = (j+1)^k := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  let u (j : ℕ) (x : s) : D :=
    if hx : ‖x.val‖ ≤ R j then
      ⟨(R j)⁻¹ • x.val, by
        change ‖_‖ ≤ 1
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hR j)).le]
        exact (inv_mul_le_iff₀ (hR j)).mpr (by simpa using hx)⟩
    else ⟨0,by simp [D]⟩
  let encode (j : ℕ) :
      (Fin (j+1) × (Fin r → Fin (t j+1))) ≃ (Fin (k*r+1) → Fin (j+1)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fun,ht,pow_succ,pow_mul]; rw [mul_comm])
  let code (j : ℕ) (x : s) := encode j
    (if ‖x.val‖ ≤ R j then 0 else ⟨min j 1,by omega⟩,(hA (t j) (u j x)).choose)
  let G (j : ℕ) (i : Fin (k*r+1) → Fin (j+1)) : s :=
    if h : ∃ x, code j x = i then h.choose else ⟨hs.choose,hs.choose_spec⟩
  refine ⟨k*r+1,2*L,by positivity,G,fun j x => ⟨code j x,?_⟩⟩
  by_cases hj : j = 0
  · exact Or.inl hj
  right
  let y := G j (code j x)
  have hcode : code j x = code j y := by
    have h : ∃ z, code j z = code j x := ⟨x,rfl⟩
    rw [show y = h.choose by unfold y G; exact dite_eq_left h]
    exact h.choose_spec.symm
  have he := (encode j).injective hcode
  have hflag := congrArg Prod.fst he
  have hidx := congrArg Prod.snd he
  by_cases hx : ‖x.val‖ ≤ R j
  · have hy : ‖y.val‖ ≤ R j := by
      by_contra h
      simp [hx,h,Fin.ext_iff] at hflag
      omega
    left
    have h1 := (hA (t j) (u j x)).choose_spec
    have h2 := (hA (t j) (u j y)).choose_spec
    dsimp only at hidx
    rw [hidx] at h1
    have h := (norm_sub_le_norm_sub_add_norm_sub (u j x).val _ (u j y).val).trans
      (add_le_add h1 ((norm_sub_rev _ _).le.trans h2))
    simp only [u,dite_eq_left hx,dite_eq_left hy,← smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr (hR j)).le,inv_mul_le_iff₀ (hR j)] at h
    have ht' : (t j : ℝ)+1 = ((j:ℝ)+1)^k := by exact_mod_cast ht j
    refine h.trans_eq ?_
    rw [ht']
    have heq : R j * Real.sqrt (1 / ((j:ℝ)+1)^k) = Real.sqrt (1 / ((j:ℝ)+1)) := by
      rw [← Real.sqrt_sq (hR j).le,← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      unfold R k
      rw [pow_succ _ (2*n),mul_comm 2 n,pow_mul]
      field_simp
    rw [← heq]
    ring
  · have hy : ¬ ‖y.val‖ ≤ R j := by
      intro h
      simp [hx,h,Fin.ext_iff] at hflag
      omega
    exact Or.inr ⟨lt_of_not_ge hx,lt_of_not_ge hy⟩

end ParticleReview
