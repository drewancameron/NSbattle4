module

public import ParticleOccupancyProgress
public import ParticleOccupancyGeometry
public import ParticleOccupancySurvival
public import ParticleOccupancyAccum
public import ParticleOccupancyCuts

/-! # Reaching a fixed count inside a moving cut

Take m equal blocks after event 2N. Their lengths grow on the scale NR
even when the extra factor R remains bounded. Each success either finds
the cut full or contributes a birth in the allowed part. The forbidden
set is avoided from initialization through the end of the prefix. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology NestedSampling Real
namespace ParticleReview.Shrinking

variable {d : ℕ} {δ : ℕ → ℝ}

theorem occupancy_start_le (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, occupancyStart n (occupancyScale n (δ n)) ≤
      completed n (2 * log (1 / δ n)) := by
  filter_upwards [(occupancy_log hδ hd).eventually (eventually_ge_atTop 2)] with n hn
  have hl := Real.log_nonneg (show 1 ≤ population n by
    unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ (by unfold population; positivity)
  rw [occupancyScale_log n (hδ n)]
  have hu : max 0 (log (1 / δ n) - log (population n)) ≤ log (1 / δ n) :=
    max_le (by linarith) (by linarith)
  linarith

/-- Lower bound for the product of the success factors over m blocks. -/
def occupancyGain (c z : ℝ) (m : ℕ) := (1 - exp (-(c*z/(8*(m:ℝ)))))^m

theorem occupancyGain_pos {c z : ℝ} {m : ℕ} (hc : 0 < c) (hz : 0 < z) (hm : 0 < m) :
    0 < occupancyGain c z m :=
  pow_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))) _

variable (M : Model d)

/-- Uniform in the cut, the forbidden set A and the allowed subset B.
The fixed budget b bounds NLπ(A) and the fixed z bounds NRπ(B) from below. -/
theorem occupancy_growth (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    ∃ H c : ℝ, 0 < H ∧ 0 < c ∧ ∀ {b : ℝ}, 0 ≤ b → ∀ {m : ℕ}, 0 < m →
      ∀ {z ε : ℝ}, 0 < z → 0 < ε → ∀ᶠ n in atTop,
      ∀ {A B : Set (Point d)} {a : ℝ}, MeasurableSet A → MeasurableSet B →
      (∀ x ∈ A, M.mass x < r 1) → (∀ x ∈ B, M.mass x < a) → Disjoint A B →
      population n * M.prior.real A * log (1 / δ n) ≤ b →
      z ≤ population n * occupancyScale n (δ n) * M.prior.real B →
      c * M.prior.real B ≤ 1/2 →
      exp (-(H*b)) * occupancyGain c z m ≤
        (runLaw M.toSamplerData n).real (occupancyProgress M A a n m
          (occupancyStart n (occupancyScale n (δ n)))) + ε := by
  obtain ⟨C,c,hC,hc,hstep⟩ := occupancy_recursion M
  obtain ⟨H,hH,havoid⟩ := occupancy_avoid M hδ hd
  refine ⟨4*C+H,c,by positivity,hc,?_⟩
  intro b hb m hm z ε hz hε
  filter_upwards [occupancy_length hm,occupancy_start_le hδ hd,
    occupancy_survival_factor hδ hd hC b,havoid b hb,
    (occupancy_compact M).eventually_le_const hε] with n hlen hju hf ha hcpt
  intro A B a hA hB hAr hBr hdis hbud hvol hsmall
  let μ := runLaw M.toSamplerData n
  let R := occupancyScale n (δ n)
  let l := occupancyLength n R m
  let k := completed n 2
  let j := occupancyStart n R
  let u := completed n (2 * log (1 / δ n))
  let x := fun t i => μ.real (occupancyProgress M A a n t i)
  let s := 1 - C * M.prior.real A
  let β := c * M.prior.real B
  have hβ : 0 ≤ β := mul_nonneg hc.le measureReal_nonneg
  obtain ⟨hsl,hpow⟩ := hf measureReal_nonneg hbud
  have hs : 0 ≤ s := le_trans (by norm_num) hsl
  have hs1 : s ≤ 1 := sub_le_self _ (mul_nonneg hC.le measureReal_nonneg)
  obtain ⟨hkj,hll,hN⟩ := hlen R (one_le_occupancyScale ..)
  obtain ⟨h₁,h₂⟩ := hstep n hA hB hAr hBr hdis
  have hg := occupancy_blocks s β hs hs1 hβ (hsmall.trans hsl) x k l m j hkj
    (fun _ _ _ _ => measureReal_nonneg) (fun t _ i _ => h₁ t i)
    (fun t ht i _ => h₂ t (ht.trans_le hN) i)
  have hinit : exp (-(H*b)) ≤ x 0 k + ε := by
    refine (ha hA hAr hbud).trans ((measureReal_mono ?_).trans
      ((measureReal_union_le ..).trans (add_le_add le_rfl hcpt)))
    intro ω hω
    rcases lt_or_ge (currentMass M n ω k) (r 1) with hq|hq
    · have hku : k ≤ u := (Nat.le_add_right _ _).trans (hkj.trans hju)
      exact Or.inl ⟨hq,fun i hi => hω i (hi.trans hku),by
        rw [Nat.cast_zero]; exact strictCount_nonneg ..⟩
    exact Or.inr hq
  have hslo : exp (-(4*C*b)) ≤ s ^ (j-k) :=
    hpow.trans (pow_le_pow_of_le_one hs hs1 ((Nat.sub_le j k).trans hju))
  have hβl : c*z/(8*(m:ℝ)) ≤ β*l := by
    calc
      _ ≤ c * (population n * R * M.prior.real B) / (8*(m:ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvol hc.le) (by positivity)
      _ = β * (population n * R / (8*(m:ℝ))) := by unfold β; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hll hβ
  have hgain : occupancyGain c z m ≤ (1 - exp (-β*l))^m := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr (exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity))))
    exact sub_le_sub_left (exp_le_exp.mpr (by linarith only [hβl])) _
  have h0 := (occupancyGain_pos hc hz hm).le
  have hle : exp (-(4*C*b)) * occupancyGain c z m ≤ 1 :=
    (mul_le_of_le_one_left h0 (exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))).trans (pow_le_one₀ (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
        (sub_le_self _ (exp_pos _).le))
  rw [show -((4*C+H)*b) = -(4*C*b) + -(H*b) by ring,exp_add,mul_right_comm]
  refine (mul_le_mul_of_nonneg_left hinit (mul_nonneg (exp_pos _).le h0)).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right
    (mul_le_mul hslo hgain h0 (pow_nonneg hs _)) (show 0 ≤ x 0 k from measureReal_nonneg)).trans hg)
    (mul_le_of_le_one_left hε.le hle)

end ParticleReview.Shrinking
