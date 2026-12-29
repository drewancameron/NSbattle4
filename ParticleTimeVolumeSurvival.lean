module

public import ParticleTimeFreePhase

/-! # Survival with a decreasing observable

In each block, a surviving path has a chance q to stop or decrease
a real observable by u. Splitting its upper tail at v and v+u
avoids integrating an exponential of the initial observable.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- The initial restriction is imposed under the original probability.
All the hypotheses on measurable events are at the start of their block. -/
theorem time_region_survival {F : ℕ → MeasurableSpace Ω} {V : Ω → ℕ → ℝ}
    {X : Ω → ℕ} {l : ℕ} {u q : ℝ}
    (hF : Monotone F) (hF' : ∀ j, F j ≤ ‹MeasurableSpace Ω›)
    (hm : ∀ j, Measurable[F j] (fun ω => V ω j))
    (hx : ∀ j, MeasurableSet[F j] {ω | j < X ω})
    (ha : ∀ ω, Antitone (V ω))
    (hu : 0 < u) (hq : q ∈ Ioc (0:ℝ) 1)
    (h : ∀ (j : ℕ) (A : Set Ω), MeasurableSet[F j] A → (∀ ω ∈ A, j < X ω) →
      q * P.real A ≤ P.real (A ∩ {ω | X ω ≤ j+l ∨ V ω (j+l) ≤ V ω j - u}))
    (B : ℝ) (k : ℕ) :
    P.real {ω | V ω 0 ≤ B ∧ k*l < X ω ∧ 0 ≤ V ω (k*l)} ≤ exp (B/u - (k:ℝ)*q/2) := by
  let E (j : ℕ) (v : ℝ) := {ω | V ω 0 ≤ B ∧ j < X ω ∧ v ≤ V ω j}
  have hE (j : ℕ) (v : ℝ) : MeasurableSet[F j] (E j v) := by
    let : MeasurableSpace Ω := F j
    exact (measurableSet_le ((hm 0).mono (hF (Nat.zero_le j)) le_rfl) measurable_const).inter
      ((hx j).inter (measurableSet_le measurable_const (hm j)))
  have hstep (j : ℕ) (v : ℝ) :
      P.real (E (j+l) v) ≤ (1-q)*P.real (E j v) + q*P.real (E j (v+u)) := by
    let A := E j v \ E j (v+u)
    let G := A ∩ {ω | X ω ≤ j+l ∨ V ω (j+l) ≤ V ω j - u}
    have hA : MeasurableSet[F j] A := (hE j v).diff (hE j _)
    have hG : q * P.real A ≤ P.real G := h j A hA (fun _ hw => hw.1.2.1)
    have hd : Disjoint G (E (j+l) v) := by
      refine disjoint_left.mpr fun ω hw he => ?_
      rcases hw.2 with hs|hs
      · exact he.2.1.not_ge hs
      · exact hw.1.2 ⟨hw.1.1.1,hw.1.1.2.1,by linarith only [he.2.2,hs]⟩
    have hs : G ∪ E (j+l) v ⊆ E j v := by
      rintro ω (hw|hw)
      · exact hw.1.1
      exact ⟨hw.1,lt_of_le_of_lt (Nat.le_add_right ..) hw.2.1,
        hw.2.2.trans (ha ω (Nat.le_add_right ..))⟩
    have hh := measureReal_mono (μ := P) hs
    rw [measureReal_union hd (hF' _ _ (hE _ _))] at hh
    have hsub : E j (v+u) ⊆ E j v :=
      fun _ hw => ⟨hw.1,hw.2.1,(le_add_of_nonneg_right hu.le).trans hw.2.2⟩
    unfold A at hG
    rw [measureReal_sdiff hsub (hF' _ _ (hE _ _))] at hG
    linarith only [hh,hG]
  have hb (m : ℕ) (v : ℝ) : P.real (E (m*l) v) ≤ exp ((B-v)/u - (m:ℝ)*q/2) := by
    induction m generalizing v with
    | zero =>
      rw [Nat.zero_mul,Nat.cast_zero,zero_mul,zero_div,sub_zero]
      rcases le_or_gt v B with hv|hv
      · exact measureReal_le_one.trans (one_le_exp (div_nonneg (sub_nonneg.mpr hv) hu.le))
      have he : E 0 v = ∅ := eq_empty_of_forall_notMem fun _ hw => hv.not_ge (hw.2.2.trans hw.1)
      rw [he,measureReal_empty]
      exact (exp_pos _).le
    | succ m ih =>
      rw [Nat.succ_mul,Nat.cast_succ]
      refine (hstep _ v).trans ((add_le_add
        (mul_le_mul_of_nonneg_left (ih v) (sub_nonneg.mpr hq.2))
        (mul_le_mul_of_nonneg_left (ih (v+u)) hq.1.le)).trans ?_)
      let t := (B-v)/u - (m:ℝ)*q/2
      rw [show (B-(v+u))/u - (m:ℝ)*q/2 = t-1 by unfold t; field_simp; ring,
          show (B-v)/u - ((m:ℝ)+1)*q/2 = t + (-q/2) by unfold t; ring,
          exp_sub t 1,exp_add]
      have he : exp t / exp 1 ≤ exp t / 2 :=
        div_le_div_of_nonneg_left (exp_pos _).le two_pos (by linarith [add_one_le_exp 1])
      change (1-q)*exp t + q*(exp t / exp 1) ≤ exp t * exp (-q/2)
      linarith only [mul_le_mul_of_nonneg_left he hq.1.le,
        mul_le_mul_of_nonneg_left (add_one_le_exp (-q/2)) (exp_pos t).le]
  simpa only [sub_zero] using hb k 0

/-- A nonnegative observable automatically meets the terminal lower
threshold, so only the restriction at the start remains. -/
theorem time_volume_survival {F : ℕ → MeasurableSpace Ω} {V : Ω → ℕ → ℝ}
    {X : Ω → ℕ} {l : ℕ} {u q : ℝ}
    (hF : Monotone F) (hF' : ∀ j, F j ≤ ‹MeasurableSpace Ω›)
    (hm : ∀ j, Measurable[F j] (fun ω => V ω j))
    (hx : ∀ j, MeasurableSet[F j] {ω | j < X ω})
    (ha : ∀ ω, Antitone (V ω)) (hn : ∀ ω j, 0 ≤ V ω j)
    (hu : 0 < u) (hq : q ∈ Ioc (0:ℝ) 1)
    (h : ∀ (j : ℕ) (A : Set Ω), MeasurableSet[F j] A → (∀ ω ∈ A, j < X ω) →
      q * P.real A ≤ P.real (A ∩ {ω | X ω ≤ j+l ∨ V ω (j+l) ≤ V ω j - u}))
    (B : ℝ) (k : ℕ) :
    P.real {ω | V ω 0 ≤ B ∧ k*l < X ω} ≤ exp (B/u - (k:ℝ)*q/2) := by
  refine (measureReal_mono ?_).trans
    (time_region_survival P hF hF' hm hx ha hu hq h B k)
  exact fun ω hw => ⟨hw.1,hw.2,hn ω _⟩

end ParticleReview.Shrinking
