module

public import Challenge

/-! # Counting until success or interruption

The active histories include the chosen starting event. A history
leaves the count at full success or at any alternative outcome. Only
probabilities on events known before the current step enter the drift.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace ParticleReview.Shrinking

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A count X on B successive steps. A j is the event that the
count is still running at completed step j. Its value after leaving A
is unrestricted. -/
structure TravelCount (P : Measure Ω) (F : ℕ → MeasurableSpace Ω)
    (X : ℕ → Ω → ℕ) (A : ℕ → Set Ω) (N B : ℕ) (r : ℝ) : Prop where
  pos : 0 < N
  rate : 0 ≤ r
  sub : ∀ j ≤ B, F j ≤ ‹MeasurableSpace Ω›
  measurable : ∀ j ≤ B, Measurable[F j] (X j)
  active : ∀ j ≤ B, MeasurableSet[F j] (A j)
  bound : ∀ j ≤ B, ∀ ω ∈ A j, X j ω < N
  nested : ∀ j < B, A (j+1) ⊆ A j
  mono : ∀ j < B, ∀ ω ∈ A (j+1), X j ω ≤ X (j+1) ω
  step : ∀ j < B, ∀ k < N, ∀ U : Set Ω, MeasurableSet[F j] U →
    (∀ ω ∈ U, ω ∈ A j ∧ X j ω = k) →
    r * max 1 (k:ℝ) / N * P.real U ≤
      P.real (U ∩ {ω | ω ∉ A (j+1) ∨ k < X (j+1) ω})

private theorem travel_count_drift {N r a b z : ℝ} (hN : 0 < N) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (k : ℕ)
    (h : r * max 1 (k:ℝ) / N * a ≤ b)
    (hz : z + b * (1 / (k+1:ℝ) / (k+2:ℝ)) ≤ a * (1 / (k+1:ℝ))) :
    z ≤ exp (-(r / (3*N))) * (a * (1 / (k+1:ℝ))) := by
  have hk : (k:ℝ)+2 ≤ 3 * max 1 (k:ℝ) := by
    linarith only [le_max_left 1 (k:ℝ),le_max_right 1 (k:ℝ)]
  have hu : r / (3*N) ≤ r * max 1 (k:ℝ) / N / (k+2:ℝ) := by
    rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_le_div_iff₀
      (by positivity) hN]
    linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ r*N by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (one_sub_le_exp_neg _)
    (by positivity : 0 ≤ a * (1 / (k+1:ℝ))))
  have hb : r / (3*N) * (a * (1 / (k+1:ℝ))) ≤ b * (1 / (k+1:ℝ) / (k+2:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ a * (1 / (k+1:ℝ)))).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ 1 / (k+1:ℝ) / (k+2:ℝ)))
    ring
  linarith only [hz,hb]

private theorem travel_count_value (k l : ℕ) (h : k < l) :
    1 / (l+1:ℝ) + 1 / (k+1:ℝ) / (k+2:ℝ) ≤ 1 / (k+1:ℝ) := by
  have hl : (k:ℝ)+2 ≤ l+1 := by
    have h' : (k:ℝ)+1 ≤ l := by exact_mod_cast h
    linarith only [h']
  refine (add_le_add (one_div_le_one_div_of_le (by positivity) hl) le_rfl).trans_eq ?_
  field_simp
  ring

variable (P : Measure Ω) [IsProbabilityMeasure P] {F : ℕ → MeasurableSpace Ω}
  {X : ℕ → Ω → ℕ} {A : ℕ → Set Ω} {N B : ℕ} {r : ℝ}

private def travelValue (X : ℕ → Ω → ℕ) (A : ℕ → Set Ω) (j : ℕ) : Ω → ℝ :=
  (A j).indicator (fun ω => 1 / ((X j ω:ℝ)+1))

private theorem travelValue_integrable (h : TravelCount P F X A N B r) (j : ℕ) (hj : j ≤ B) :
    Integrable (travelValue X A j) P := by
  have hm : Measurable (X j) := (h.measurable j hj).mono (h.sub j hj) le_rfl
  apply Integrable.indicator _ (h.sub j hj _ (h.active j hj))
  have hv : Measurable (fun k : ℕ => 1 / ((k:ℝ)+1)) := measurable_of_countable _
  refine (integrable_const (1:ℝ)).mono' (hv.comp hm).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by norm_num) (by simp) |>.trans_eq (one_div_one)

private theorem travelValue_step (h : TravelCount P F X A N B r) (j : ℕ) (hj : j < B) :
    (∫ ω, travelValue X A (j+1) ω ∂P) ≤ exp (-(r / (3*N))) *
      ∫ ω, travelValue X A j ω ∂P := by
  let U (k : Fin N) := A j ∩ {ω | X j ω = k.val}
  have hU (k : Fin N) : MeasurableSet[F j] (U k) :=
    (h.active j hj.le).inter ((h.measurable j hj.le) (measurableSet_singleton k.val))
  have hm (k : Fin N) := h.sub j hj.le _ (hU k)
  have hd : Pairwise (fun k l => Disjoint (U k) (U l)) := by
    intro k l hne
    exact disjoint_left.mpr fun _ hk hl => hne (Fin.ext (hk.2.symm.trans hl.2))
  have hi := travelValue_integrable P h j hj.le
  have hi' := travelValue_integrable P h (j+1) hj
  have he (i) (hiB : i ≤ B) (hs : A i ⊆ A j) (hI : Integrable (travelValue X A i) P) :
      (∫ ω, travelValue X A i ω ∂P) =
        ∑ k, ∫ ω in U k, travelValue X A i ω ∂P := by
    rw [← integral_iUnion_fintype hm hd (fun _ => hI.integrableOn)]
    have hsub : A i ⊆ ⋃ k, U k := fun ω hw => mem_iUnion.mpr
      ⟨⟨X j ω,h.bound j hj.le ω (hs hw)⟩,hs hw,rfl⟩
    unfold travelValue
    have hm' := h.sub i hiB _ (h.active i hiB)
    rw [integral_indicator hm',setIntegral_indicator hm',inter_eq_right.mpr hsub]
  rw [he _ hj (h.nested j hj) hi',he j hj.le Subset.rfl hi,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  let G := {ω | ω ∉ A (j+1) ∨ k.val < X (j+1) ω}
  have hG : MeasurableSet G := (h.sub (j+1) hj _ (h.active _ hj)).compl.union
    ((h.measurable _ hj).mono (h.sub _ hj) le_rfl (measurableSet_Ioi (a := k.val)))
  have hu := h.step j hj k k.isLt (U k) (hU k) (fun _ hw => hw)
  have hV : (∫ ω in U k, travelValue X A j ω ∂P) = P.real (U k) * (1 / (k.val+1:ℝ)) := by
    rw [← smul_eq_mul,← setIntegral_const]
    apply setIntegral_congr_fun (hm k)
    intro ω hω
    rw [travelValue,indicator_of_mem hω.1,hω.2]
  rw [hV]
  refine travel_count_drift (Nat.cast_pos.mpr h.pos) h.rate measureReal_nonneg k hu ?_
  let b : ℝ := 1 / (k.val+1:ℝ) / (k.val+2:ℝ)
  have hb : Integrable (G.indicator (fun _ => b)) P := (integrable_const _).indicator hG
  have hh : (∫ ω in U k, travelValue X A (j+1) ω + G.indicator (fun _ => b) ω ∂P) ≤
      ∫ _ in U k, 1 / (k.val+1:ℝ) ∂P := by
    refine setIntegral_mono_on (hi'.add hb).integrableOn (integrable_const _).integrableOn (hm k) ?_
    intro ω hw
    by_cases hω : ω ∈ A (j+1)
    · rw [travelValue,indicator_of_mem hω]
      by_cases hk : k.val < X (j+1) ω
      · rw [indicator_of_mem (show ω ∈ G from Or.inr hk)]
        exact travel_count_value _ _ hk
      have hx : X (j+1) ω = k.val :=
        le_antisymm (not_lt.mp hk) (hw.2 ▸ h.mono j hj ω hω)
      rw [indicator_of_notMem (show ω ∉ G from not_or.mpr ⟨not_not.mpr hω,hk⟩),hx,add_zero]
    rw [travelValue,indicator_of_notMem hω,zero_add,indicator_of_mem (show ω ∈ G from Or.inl hω)]
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k.val])
  rw [integral_add hi'.integrableOn hb.integrableOn,setIntegral_indicator hG,setIntegral_const,
    setIntegral_const,smul_eq_mul,smul_eq_mul] at hh
  exact hh

/-- Failure on the chosen starting histories has the reciprocal count
bound. The histories are left unnormalised, also when their mass is zero. -/
theorem time_travel_count (h : TravelCount P F X A N B r) :
    P.real (A B) ≤ N * exp (-(r * B / (3*N))) * P.real (A 0) := by
  have hi (j : ℕ) := travelValue_integrable P h j
  have hrec (j : ℕ) (hj : j ≤ B) : (∫ ω, travelValue X A j ω ∂P) ≤
      exp (-(r * j / (3*N))) * P.real (A 0) := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,zero_div,neg_zero,exp_zero,one_mul]
      rw [← integral_indicator_one (h.sub 0 hj _ (h.active _ hj))]
      refine integral_mono (hi _ hj) ((integrable_const _).indicator (h.sub _ hj _ (h.active _ hj))) ?_
      intro ω
      apply indicator_le_indicator
      change 1 / ((X 0 ω:ℝ)+1) ≤ 1
      exact div_le_self (by norm_num) (by simp)
    | succ j ih =>
      refine (travelValue_step P h j hj).trans
        ((mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le).trans_eq ?_)
      rw [← mul_assoc,← exp_add,Nat.cast_succ]
      congr 2
      ring
  have hB := h.sub _ le_rfl _ (h.active _ le_rfl)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrec B le_rfl) (Nat.cast_nonneg _))
  rw [← integral_indicator_one hB,← integral_const_mul]
  refine integral_mono ((integrable_const _).indicator hB) ((hi B le_rfl).const_mul _) ?_
  intro ω
  change _ ≤ N * travelValue X A B ω
  by_cases hw : ω ∈ A B
  · rw [travelValue,indicator_of_mem hw,indicator_of_mem hw,← mul_div_assoc,mul_one]
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast h.bound B le_rfl ω hw)
  rw [travelValue,indicator_of_notMem hw,indicator_of_notMem hw,mul_zero]

end ParticleReview.Shrinking
