module

public import ParticleLateFamilyInner
public import ParticleLateUniform

/-! # Integer time windows for the largest live Gaussian family

At time l use the strict cut with mass min(1, exp(-l)/c).
On the event of entry by l, every live descendant in the next
unit interval is a recorded member of its founder's restricted
history. The deterministic second moment cost grows as exp(l).
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking.Founder
variable {d : ℕ} {M : Model d} {a D c C ε : ℝ} {n l : ℕ}

def cut (c : ℝ) (l : ℕ) := min 1 (r l / c)

theorem cut_mem (hc : 0 < c) (l : ℕ) : cut c l ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min one_pos (div_pos (Real.exp_pos _) hc),min_le_left ..⟩

theorem integer_le (n l : ℕ) : (completed n l : ℝ) ≤ population n * l :=
  Nat.floor_le (by unfold population; positivity)

private theorem elapsed (hl : (l:ℝ) ≤ 2*Real.log (population n)) :
    (completed n ((l:ℝ)+1) : ℝ) / (n+1:ℝ) ≤ l+4 ∧
      (completed n ((l:ℝ)+1) : ℝ) / (n+1:ℝ) ≤ 2*((l:ℝ)+1) := by
  have hN : 0 < population n := by unfold population; positivity
  have ht : (completed n ((l:ℝ)+1) : ℝ) ≤ population n * ((l:ℝ)+1) :=
    Nat.floor_le (by positivity)
  have hq := hl.trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hN) zero_le_two)
  unfold population at ht hq
  constructor <;> rw [div_le_iff₀ (by positivity)]
  · linarith [Nat.cast_nonneg (α := ℝ) n]
  · linarith [Nat.cast_nonneg (α := ℝ) n,mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (Nat.cast_nonneg (α := ℝ) l)]

private theorem cut_sqrt (hc : 0 < c) (l : ℕ) :
    Real.sqrt (cut c l) * (2*((l:ℝ)+1)) ≤ 4 / Real.sqrt c := by
  have ht := Real.sqrt_le_sqrt (show cut c l ≤ r l / c from min_le_right ..)
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*((l:ℝ)+1))).trans
  rw [Real.sqrt_div (show 0 ≤ r l from (Real.exp_pos _).le),div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hc)]
  unfold r
  rw [← Real.exp_half,neg_div,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp ((l:ℝ)/2)]

def blockConstant (D c : ℝ) := (4+2*D) * Real.exp (8 + D*(4/Real.sqrt c)) / c

theorem blockConstant_nonneg (hD : 0 ≤ D) (hc : 0 < c) : 0 ≤ blockConstant D c := by
  unfold blockConstant
  positivity

private theorem block_scale (hD : 0 ≤ D) (hc : 0 < c)
    (hl : (l:ℝ) ≤ 2 * Real.log (population n)) :
    let k := completed n ((l:ℝ)+1)
    let a := cut c l
    (4+2*D)*a*Real.exp (k*((2+D*Real.sqrt a)/(n+1:ℝ))) ≤
      blockConstant D c * Real.exp l := by
  intro k a
  let B := 8 + D * (4 / Real.sqrt c)
  let s := (k:ℝ) / (n+1:ℝ)
  obtain ⟨h1,h2⟩ := elapsed hl
  have hx : s * Real.sqrt a ≤ 4 / Real.sqrt c := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans (cut_sqrt hc l)
  have hz : (k:ℝ)*((2+D*Real.sqrt a)/(n+1:ℝ)) ≤ B + 2*l := by
    change s ≤ l+4 at h1
    rw [show (k:ℝ)*((2+D*Real.sqrt a)/(n+1:ℝ)) = 2*s + D*(s*Real.sqrt a) by
      unfold s; ring]
    unfold B
    linarith only [h1,mul_le_mul_of_nonneg_left hx hD]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left
      (show a ≤ r l / c from min_le_right ..) (by positivity : 0 ≤ 4+2*D))
    (Real.exp_le_exp.mpr hz) (Real.exp_pos _).le
    (by unfold r; positivity)).trans_eq
  have he : r l * Real.exp (B + 2*l) = Real.exp B * Real.exp l := by
    rw [r,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  change _ = (4+2*D)*Real.exp B / c * Real.exp l
  rw [show (4+2*D)*(r l/c)*Real.exp (B+2*l) =
    (4+2*D)*(r l*Real.exp (B+2*l))/c by ring,he]
  ring

def blockEvent (M : Model d) (ε : ℝ) (n l : ℕ) :=
  {ω | ∃ j ∈ Finset.Icc (completed n l) (completed n ((l:ℝ)+1)), ∃ i,
    ε * population n ≤ familyLiveCount (.gaussian M) n j i ω}

def horizonEvent (M : Model d) (ε : ℝ) (n : ℕ) (H : ℝ) :=
  {ω | ∃ j ≤ completed n H, ∃ i,
    ε * population n ≤ familyLiveCount (.gaussian M) n j i ω}

theorem block_bound (M : Model d) (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hq : ∀ (k : ℕ) {a : ℝ}, 0 < a → a ≤ 1 →
      (k:ℝ) ≤ 2 * population n * Real.log (population n) → remainingWeight n k ≤ c * a →
      (runLaw M.toSamplerData n).real {ω | a ≤ (RefreshSchedule.gaussian M).currentMass n ω k} ≤
        C / (population n * a))
    (hi : ∀ (k : ℕ) {a ε : ℝ}, a ∈ Icc (0:ℝ) 1 → 0 < ε →
      (runLaw M.toSamplerData n).real {ω | ∃ j ≤ k, ∃ i,
        ε * population n ≤ familyRecord (.gaussian M) n j i ω (rankMark M a)} ≤
        (4+2*D)*a*Real.exp (k*((2+D*Real.sqrt a)/(n+1:ℝ))) / (ε^2 * population n))
    (hl : (l:ℝ) ≤ 2 * Real.log (population n)) (hε : 0 < ε) :
    (runLaw M.toSamplerData n).real (blockEvent M ε n l) ≤
      (C*c + blockConstant D c / ε^2) * Real.exp l / population n := by
  let S := RefreshSchedule.gaussian M
  let μ := runLaw M.toSamplerData n
  let a := cut c l
  let j := completed n l
  let k := completed n ((l:ℝ)+1)
  have hN : 0 < population n := by unfold population; positivity
  have ha : a ∈ Ioc (0:ℝ) 1 := cut_mem hc l
  have hu : μ.real {ω | a ≤ S.currentMass n ω j} ≤ C*c*Real.exp l/population n := by
    rcases le_total 1 (r l/c) with hh|hh
    · have h0 : {ω | a ≤ S.currentMass n ω j} = ∅ := by
        ext ω
        have hx : S.currentMass n ω j < 1 := by
          rw [← S.mass_deleted_succ]
          exact M.mass_lt_one _
        simp [a,cut,min_eq_left hh,hx.not_ge]
      rw [h0,measureReal_empty]
      positivity
    · have he : a = r l/c := min_eq_right hh
      have ht : (j:ℝ) ≤ 2 * population n * Real.log (population n) :=
        (integer_le n l).trans ((mul_le_mul_of_nonneg_left hl hN.le).trans_eq (by ring))
      have hv : remainingWeight n j ≤ c*a := by
        rw [he,mul_div_cancel₀ _ hc.ne',remainingWeight_integer]; exact le_rfl
      apply (hq j ha.1 ha.2 ht hv).trans_eq
      rw [he,r,Real.exp_neg]
      field_simp
  have hh := (hi k ⟨ha.1.le,ha.2⟩ hε).trans
    (div_le_div_of_nonneg_right (block_scale hD hc hl) (by positivity))
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hu hh).trans_eq (by ring)))
  rintro ω ⟨j',hj',i,h⟩
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj'
  rcases le_or_gt a (S.currentMass n ω j) with hq'|hq'
  · exact Or.inl hq'
  right
  refine ⟨j',h2,i,h.trans ?_⟩
  have he (m) : rankMark M a (S.live n ω j' m) = 1 :=
    ite_eq_left ((S.mass_live_le_currentMass n ω j' m).trans_lt
      ((S.antitone_currentMass n ω h1).trans_lt hq'))
  have he' : familyLive S n j' i ω (rankMark M a) = familyLiveCount S n j' i ω := by
    simp [familyLive,familyLiveCount,he]
  exact he'.symm.trans_le (record_live S (g := rankMark M a) (rankMark_nonneg M a) n j' i ω)

end ParticleReview.Shrinking.Founder
