module

public import ParticleTimeVolumeSurvival

/-! # Crossing a high interval before the strict hit

An upper bound for a first crossing, for an adapted real process.
Small individual increases would force the process to stay in a narrow
interval through many blocks before reaching its upper endpoint. A
drop in any one block may happen at a random time inside that block.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace ParticleReview.Shrinking
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {F : ℕ → MeasurableSpace Ω} {V : Ω → ℕ → ℝ} {X : Ω → ℕ}
  {l : ℕ} {u w R q : ℝ}

private def energyStay (X : Ω → ℕ) (V : Ω → ℕ → ℝ) (R w : ℝ) (i m : ℕ) : Set Ω :=
  {ω | i+m < X ω ∧ ∀ j, i ≤ j → j ≤ i+m → V ω j ∈ Ioc (R+w) (R+2*w)}

private theorem energy_stay (hF : Monotone F) (hF' : ∀ j, F j ≤ ‹MeasurableSpace Ω›)
    (hm : ∀ j, Measurable[F j] (fun ω => V ω j))
    (hx : ∀ j, MeasurableSet[F j] {ω | j < X ω}) (hq : q ≤ 1)
    (h : ∀ (j : ℕ) (A : Set Ω), MeasurableSet[F j] A →
      (∀ ω ∈ A, j < X ω ∧ R+w ≤ V ω j) →
      q * P.real A ≤ P.real (A ∩ {ω | X ω ≤ j+l ∨ ∃ k, j ≤ k ∧ k ≤ j+l ∧ V ω k ≤ V ω j - w}))
    (i k : ℕ) :
    P.real (energyStay X V R w i (k*l)) ≤ exp (-(k:ℝ)*q) := by
  let A m := energyStay X V R w i m
  have hA (m : ℕ) : MeasurableSet[F (i+m)] (A m) := by
    let : MeasurableSpace Ω := F (i+m)
    apply (hx (i+m)).inter
    change MeasurableSet {ω | ∀ j, i ≤ j → j ≤ i+m → V ω j ∈ Ioc (R+w) (R+2*w)}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun hj => (hm j).mono (hF hj) le_rfl measurableSet_Ioc
  induction k with
  | zero => simp
  | succ k ih =>
    let j := i+k*l
    let G := A (k*l) ∩ {ω | X ω ≤ j+l ∨ ∃ r, j ≤ r ∧ r ≤ j+l ∧ V ω r ≤ V ω j - w}
    have hG : q * P.real (A (k*l)) ≤ P.real G :=
      h j _ (hA _) (fun ω hw => ⟨hw.1,(hw.2 j (Nat.le_add_right ..) le_rfl).1.le⟩)
    have hd : Disjoint G (A ((k+1)*l)) := by
      refine disjoint_left.mpr fun ω hw he => ?_
      have hj : i+(k+1)*l = j+l := by unfold j; rw [Nat.succ_mul, Nat.add_assoc]
      rcases hw.2 with hs|⟨r,hr,hr',hv⟩
      · exact (not_lt_of_ge (hj.symm ▸ hs : X ω ≤ i+(k+1)*l)) he.1
      have h₁ := (hw.1.2 j (Nat.le_add_right ..) le_rfl).2
      have h₂ := (he.2 r ((Nat.le_add_right i (k*l)).trans hr) (hr'.trans_eq hj.symm)).1
      linarith only [h₁,h₂,hv]
    have hsub : G ∪ A ((k+1)*l) ⊆ A (k*l) := by
      have hle : i+k*l ≤ i+(k+1)*l := Nat.add_le_add_left (Nat.mul_le_mul_right l (Nat.le_succ _)) _
      rintro ω (hw|hw)
      · exact hw.1
      exact ⟨hle.trans_lt hw.1,fun r hr hr' => hw.2 r hr (hr'.trans hle)⟩
    have hsum := measureReal_mono (μ := P) hsub
    rw [measureReal_union hd (hF' _ _ (hA _))] at hsum
    calc
      _ ≤ (1-q)*P.real (A (k*l)) := by change P.real (A _) ≤ _; linarith only [hsum,hG]
      _ ≤ (1-q)*exp (-(k:ℝ)*q) := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hq)
      _ ≤ exp (-q)*exp (-(k:ℝ)*q) := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg q) (exp_pos _).le
      _ = _ := by rw [← exp_add,Nat.cast_succ]; congr 1; ring

private theorem energy_cross_path (V : ℕ → ℝ) (X H m : ℕ)
    (hx : H < X) (h0 : V 0 ≤ R+w) (hu : 0 ≤ u) (hs : ((m:ℝ)+1)*u ≤ w)
    (hb : ∀ j < H, V (j+1) ≤ V j + u) (he : ∃ j ≤ H, R+2*w < V j) :
    ∃ i < H, i+m < X ∧ ∀ j, i ≤ j → j ≤ i+m → V j ∈ Ioc (R+w) (R+2*w) := by
  classical
  let j := Nat.find he
  have hj : j ≤ H ∧ R+2*w < V j := Nat.find_spec he
  have hg (s k : ℕ) (hsk : s+k ≤ H) : V (s+k) ≤ V s + k*u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,Nat.cast_succ]
      linarith only [ih (by omega),hb (s+k) (by omega)]
  have hlow (s : ℕ) (hsj : s ≤ j) (hh : j ≤ s+m+1) : R+w < V s := by
    have hl := hg s (j-s) (by omega)
    rw [Nat.add_sub_of_le hsj] at hl
    have hm : ((j-s:ℕ):ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (by omega : j-s ≤ m+1)
    linarith only [hj.2,hl,hs,mul_le_mul_of_nonneg_right hm hu]
  have ht : m+1 < j := lt_of_not_ge fun ht => h0.not_gt (hlow 0 (Nat.zero_le _) (by omega))
  refine ⟨j-1-m,by omega,by omega,fun r hr hr' => ⟨hlow r (by omega) (by omega),?_⟩⟩
  exact le_of_not_gt (fun h => Nat.find_min he (show r < j by omega) ⟨by omega,h⟩)

/-- The first term charges only the starting point. The other two
terms account for large positive jumps and long visits without a drop. -/
theorem time_energy_cross (hF : Monotone F) (hF' : ∀ j, F j ≤ ‹MeasurableSpace Ω›)
    (hm : ∀ j, Measurable[F j] (fun ω => V ω j))
    (hx : ∀ j, MeasurableSet[F j] {ω | j < X ω}) (hq : q ≤ 1)
    (h : ∀ (j : ℕ) (A : Set Ω), MeasurableSet[F j] A →
      (∀ ω ∈ A, j < X ω ∧ R+w ≤ V ω j) →
      q * P.real A ≤ P.real (A ∩ {ω | X ω ≤ j+l ∨ ∃ k, j ≤ k ∧ k ≤ j+l ∧ V ω k ≤ V ω j - w}))
    (H k : ℕ) (hu : 0 ≤ u) (hs : (((k*l:ℕ):ℝ)+1)*u ≤ w)
    {r : ℝ} (hb : ∀ j, P.real {ω | V ω (j+1) > V ω j + u} ≤ r) :
    P.real {ω | H < X ω ∧ ∃ j ≤ H, R+2*w < V ω j} ≤
      P.real {ω | R+w < V ω 0} + H * (r + exp (-(k:ℝ)*q)) := by
  let A (i : Fin H) := {ω | V ω (i.val+1) > V ω i.val + u} ∪ energyStay X V R w i.val (k*l)
  have hA (i : Fin H) : P.real (A i) ≤ r + exp (-(k:ℝ)*q) :=
    (measureReal_union_le ..).trans (add_le_add (hb _) (energy_stay P hF hF' hm hx hq h _ _))
  refine (measureReal_mono (s₂ := {ω | R+w < V ω 0} ∪ ⋃ i, A i) ?_).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl ((measureReal_iUnion_fintype_le A).trans
      ((Finset.sum_le_sum (fun i _ => hA i)).trans_eq (by simp [mul_add])))))
  intro ω hw
  by_cases h0 : R+w < V ω 0
  · exact Or.inl h0
  refine Or.inr (mem_iUnion.mpr ?_)
  by_cases hi : ∃ j < H, V ω (j+1) > V ω j + u
  · obtain ⟨j,hj,hj'⟩ := hi
    exact ⟨⟨j,hj⟩,Or.inl hj'⟩
  push Not at hi
  obtain ⟨i,h₁,h₂⟩ := energy_cross_path (V ω) (X ω) H (k*l) hw.1
    (le_of_not_gt h0) hu hs hi hw.2
  exact ⟨⟨i,h₁⟩,Or.inr h₂⟩

end ParticleReview.Shrinking
