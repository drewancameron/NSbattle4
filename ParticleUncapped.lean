module

public import ParticleJointLaw
public import ParticleFamilyLive
public import ParticleSuccess

/-! # A3. First strict clearance with no event cap

The time search starts at event zero. A non-hit returns zero in the entire
report, including the survival coordinate. The finite search horizon only
enters the comparison to A1. The value on an actual hit uses the live cloud
after exactly that many replacements.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview

/-- Four outputs at a qualifying event, in the order of A1. -/
def clearanceValue (n : ℕ) (L : ℕ → ℝ) (i : Fin 4) (j : ℕ) : ℝ :=
  let p := (1 - 1 / population n)^j
  if i = 0 then j / population n else if i = 1 then p else if i = 2 then L j else p * L j

open Classical in
/-- Search all completed indices, including zero. In particular a failure to
ever clear is distinguished from a successful hit at zero before evaluating
the product weight. -/
def firstStrictValue (n : ℕ) (b : ℝ) (q L : ℕ → ℝ) (i : Fin 4) : ℝ :=
  if h : ∃ j, q j < r b then clearanceValue n L i (Nat.find h) else 0

theorem firstStrictValue_of_miss (n : ℕ) (b : ℝ) (q L : ℕ → ℝ) (i : Fin 4)
    (hm : ∀ j, r b ≤ q j) : firstStrictValue n b q L i = 0 := by
  rw [firstStrictValue,dite_eq_right (fun ⟨j,hj⟩ => hj.not_ge (hm j))]

theorem firstStrictValue_first (n : ℕ) (b : ℝ) (q L : ℕ → ℝ) (i : Fin 4)
    (hc : ∃ j, q j < r b) :
    ∃ j, q j < r b ∧ (∀ k < j, r b ≤ q k) ∧
      firstStrictValue n b q L i = clearanceValue n L i j := by
  classical
  rw [firstStrictValue,dite_eq_left hc]
  exact ⟨Nat.find hc,Nat.find_spec hc,fun k hk => not_lt.mp (Nat.find_min hc hk),rfl⟩

theorem measurable_firstStrictValue {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (b : ℝ)
    {q L : Ω → ℕ → ℝ} (hq : ∀ j, Measurable (fun ω => q ω j))
    (hL : ∀ j, Measurable (fun ω => L ω j)) (i : Fin 4) :
    Measurable (fun ω => firstStrictValue n b (q ω) (L ω) i) := by
  classical
  let A := {ω | ∃ j, q ω j < r b}
  have hs (j) : MeasurableSet {ω | q ω j < r b} := measurableSet_lt (hq j) measurable_const
  have ha : MeasurableSet A := by
    unfold A
    rw [ofPred_exists]
    exact MeasurableSet.iUnion hs
  have hj : Measurable (fun ω : A => Nat.find ω.2) := by
    apply measurable_find
    exact fun j => measurable_subtype_coe (hs j)
  have hV : Measurable (fun p : Ω × ℕ => clearanceValue n (L p.1) i p.2) := by
    apply measurable_from_prod_countable_left
    intro j
    simp only [clearanceValue]
    split_ifs
    · exact measurable_const
    · exact measurable_const
    · exact hL j
    · exact (hL j).const_mul _
  exact Measurable.dite (hV.comp (measurable_subtype_coe.prodMk hj)) measurable_const ha

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- Only the strict reports change. Ordinary records and exact completed
totals may remain in the same finite list. -/
def uncappedStatistic (q : Report d H) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  match q.kind with
  | .threshold i => firstStrictValue n q.time (S.currentMass n ω)
      (fun j => S.liveMean n ω j q.mark) i
  | _ => statistic S q n ω

def uncappedValue (q : Report d H) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * (uncappedStatistic S q n ω - target M q)

theorem measurable_uncappedValue (q : Report d H) (n : ℕ) : Measurable (uncappedValue S q n) := by
  change Measurable (fun ω => uncappedValue S q n ω)
  unfold uncappedValue uncappedStatistic
  cases hk : q.kind with
  | threshold i =>
    exact ((measurable_firstStrictValue n q.time (S.measurable_currentMass n)
      (fun j => measurable_scheduled_liveMean S q.measurable n j) i).sub_const _).const_mul _
  | record | total =>
    have hm : Measurable (fun ω => reportValue S q n ω) := measurable_reportValue S q n
    simpa only [reportValue_eq] using hm

/-- A successful search returns this very first hit, including a first
success at the cap. The failed capped fallback need not agree. -/
theorem firstStrictValue_eq_hitValue (H b : ℝ) (f : Point d → ℝ) (i : Fin 4)
    (n : ℕ) (ω : Noise M.toSamplerData n) (hc : S.currentMass n ω (completed n H) < r b) :
    firstStrictValue n b (S.currentMass n ω) (fun j => S.liveMean n ω j f) i =
      hitValue S H b f i n ω := by
  obtain ⟨j,hj,hmin,he⟩ := firstStrictValue_first n b (S.currentMass n ω)
    (fun j => S.liveMean n ω j f) i ⟨_,hc⟩
  have h : j = hit S H b n ω := by
    apply le_antisymm
    · exact le_of_not_gt fun hlt =>
        ((hit_success_iff S H b n ω).mpr hc).not_ge (hmin _ hlt)
    · exact le_of_not_gt fun hlt => hj.not_ge ((lt_hit_iff S H b n ω j).mp hlt).2
  rw [he,h]
  rfl

theorem uncappedValue_agrees (q : Report d H) (n : ℕ) (ω : Noise M.toSamplerData n)
    (hc : ∀ i, q.kind = .threshold i → S.currentMass n ω (completed n H) < r q.time) :
    uncappedValue S q n ω = reportValue S q n ω := by
  rw [uncappedValue,reportValue_eq]
  congr 2
  unfold uncappedStatistic
  cases hk : q.kind with
  | threshold i =>
    rw [statistic,hk]
    exact firstStrictValue_eq_hitValue S H _ _ _ n ω (hc i hk)
  | record | total => rfl

theorem abs_clearanceValue_le (n : ℕ) (L : ℕ → ℝ) {C : ℝ}
    (hL : ∀ j, |L j| ≤ C) {i : Fin 4} (hi : i ≠ 0) (j : ℕ) :
    |clearanceValue n L i j| ≤ 1 + C := by
  have hC := (abs_nonneg _).trans (hL 0)
  have hp := hitProduct_bounds n j
  rw [clearanceValue]
  simp only [hi,ite_false]
  split_ifs
  · exact ((abs_of_nonneg hp.1).trans_le hp.2).trans (le_add_of_nonneg_right hC)
  · exact (hL j).trans (le_add_of_nonneg_left zero_le_one)
  · rw [abs_mul,abs_of_nonneg hp.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans
      ((hL j).trans (le_add_of_nonneg_left zero_le_one))

/-- All three bounded outputs have a common deterministic bound even on
the exceptional streams where the search never terminates. -/
theorem abs_firstStrictValue_le (n : ℕ) (b : ℝ) (q L : ℕ → ℝ) {C : ℝ}
    (hL : ∀ j, |L j| ≤ C) {i : Fin 4} (hi : i ≠ 0) :
    |firstStrictValue n b q L i| ≤ 1 + C := by
  have hC := (abs_nonneg _).trans (hL 0)
  by_cases h : ∃ j, q j < r b
  · obtain ⟨j,_,_,he⟩ := firstStrictValue_first n b q L i h
    rw [he]
    exact abs_clearanceValue_le n L hL hi j
  · rw [firstStrictValue,dite_eq_right h,abs_zero]
    positivity

end ParticleReview
