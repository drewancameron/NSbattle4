module

public import ParticleTimeSeparationMix
public import ParticleTimeTravelInner

/-! # The first block spanning all directions

Remove the first complete block at each start. Charge large travel
directly to that travel. For a final incomplete block a witness pays
against H. Elsewhere a witness pays against the decrease of the
averaged cap. This proves the common direction estimate for the whole
sequence once witnesses are known on the short blocks.
-/

@[expose] public section
noncomputable section
open NestedSampling Finset
namespace ParticleReview.Shrinking.SeparationChain
variable {d : ℕ} (C : SeparationChain d) {a b : ℕ} {L θ γ δ : ℝ}

/-- A block that either does not span, or first spans at the final
index, has a large term of (5) whenever its travel is controlled.
The dimension reduction supplies this property. -/
def shortWitness (L θ γ : ℝ) : Prop :=
  ∀ a b, C.l ≤ a → a < b → b ≤ C.r →
    (¬ C.complete a b θ ∨ ¬ C.complete a (b-1) θ) →
    0 < C.mass a b → C.t b - C.t a ≤ 8*L*C.mass a b →
    C.witness a b (γ * C.mass a b)

private theorem complete_drop (hd : 0 < d) (ha : C.l ≤ a) (hb : b ≤ C.r)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/2) (hγ : 0 < γ) (hmix : θ/2 * (8*L) ≤ γ/4)
    (hc : C.complete a b θ) (hw : C.witness a b (γ*C.mass a b))
    (ht : C.t b - C.t a ≤ 8*L*C.mass a b) :
    ((θ/2 * (θ/(2*d)))^d * (γ/2)) * C.mass a b ≤
      C.average a - C.average b + C.η * (C.t b - C.t a) := by
  obtain ⟨z,hz⟩ := time_travel_inner_ball hd (C.body_convex a b) (C.body_zero a b)
    (C.body_compact a b) hθ (C.body_normals hc)
  rw [mul_assoc]
  refine C.average_of_witness ha hb hw (by positivity) hz (half_pos hθ)
    (by linarith only [hθ']) ?_
  have hM := C.mass_nonneg ha hb
  linarith only [mul_le_mul_of_nonneg_left ht (half_pos hθ).le,
    mul_le_mul_of_nonneg_right hmix hM,
    mul_le_mul_of_nonneg_right hθ' (mul_nonneg hγ.le hM)]

private theorem large_travel (hL : 1 ≤ L) (hδ : 0 ≤ δ)
    (hab : a ≤ b) (ht : 8*L*C.mass a b < C.t b - C.t a) :
    δ*C.mass a b ≤ C.average a - C.average b + (C.η + δ/(8*L))*(C.t b - C.t a) := by
  have hl := zero_lt_one.trans_le hL
  have h := mul_le_mul_of_nonneg_left ht.le (show 0 ≤ δ/(8*L) by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : 8*L ≠ 0)] at h
  linarith only [h,C.average_anti hab,mul_nonneg C.hη (sub_nonneg.mpr (C.mono hab))]

/-- The chain inequality. The factor δ is the gain γ/2 times the
fraction of unit volume occupied by the ball of mixed directions. -/
theorem blocks_bound (hd : 0 < d) (hL : 1 ≤ L)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/2) (hγ : 0 < γ) (hmix : θ/2 * (8*L) ≤ γ/4)
    (hδ : δ = (θ/2 * (θ/(2*d)))^d * (γ/2)) (hδ' : δ ≤ γ)
    (hw : C.shortWitness L θ γ) :
    δ * C.mass C.l C.r ≤ 2*C.H + (2*C.η + δ/(8*L))*(C.t C.r - C.t C.l) := by
  classical
  have hδ₀ : 0 ≤ δ := by rw [hδ]; positivity
  have hl := zero_lt_one.trans_le hL
  have hdiv : 0 ≤ δ/(8*L) := by positivity
  have hcoef := add_nonneg C.hη hdiv
  have chain (a : ℕ) (ha : C.l ≤ a) (har : a ≤ C.r) :
      δ * C.mass a C.r ≤ C.H + (C.average a - C.average C.r) +
        (C.η + δ/(8*L))*(C.t C.r - C.t a) := by
    induction hk : C.r-a using Nat.strong_induction_on generalizing a with
    | h k ih =>
      by_cases he : ∃ b, a < b ∧ b ≤ C.r ∧ C.complete a b θ
      · let b := Nat.find he
        obtain ⟨hab,hb,hc⟩ : a < b ∧ b ≤ C.r ∧ C.complete a b θ := Nat.find_spec he
        have hi := ih (C.r-b) (by omega) b (ha.trans hab.le) hb rfl
        have hs : C.mass a b + C.mass b C.r = C.mass a C.r :=
          sum_Ico_consecutive C.u hab.le hb
        rw [← hs,mul_add]
        suffices δ * C.mass a b ≤ C.average a - C.average b +
            (C.η + δ/(8*L))*(C.t b - C.t a) by linarith only [this,hi]
        by_cases ht : C.t b - C.t a ≤ 8*L*C.mass a b
        · by_cases hM : 0 < C.mass a b
          · have hpre : ¬ C.complete a (b-1) θ := by
              intro hpre
              have he' : a < b-1 := by
                let i₀ : Fin d := ⟨0,hd⟩
                let e := EuclideanSpace.basisFun (Fin d) ℝ
                obtain ⟨i,hi,_⟩ := hpre (e i₀) (e.orthonormal.1 i₀)
                exact nonempty_Ico.mp ⟨i,hi⟩
              exact Nat.find_min he (show b-1 < Nat.find he from
                show b-1 < b by omega) ⟨he',by omega,hpre⟩
            have h := C.complete_drop hd ha hb hθ hθ' hγ hmix hc
              (hw a b ha hab hb (Or.inr hpre) hM ht) ht
            rw [← hδ] at h
            linarith only [h,mul_nonneg hdiv (sub_nonneg.mpr (C.mono hab.le))]
          linarith only [mul_nonpos_of_nonneg_of_nonpos hδ₀ (le_of_not_gt hM),
            C.average_anti hab.le,mul_nonneg hcoef (sub_nonneg.mpr (C.mono hab.le))]
        exact C.large_travel hL hδ₀ hab.le (lt_of_not_ge ht)
      by_cases ht : C.t C.r - C.t a ≤ 8*L*C.mass a C.r
      · have h : δ*C.mass a C.r ≤ C.H := by
          by_cases hM : 0 < C.mass a C.r
          · have har' : a < C.r := by
              by_contra! hr
              have : a = C.r := le_antisymm har hr
              simp [mass,this] at hM
            obtain ⟨i,hi,hu,p,hp,hg⟩ := hw a C.r ha har' le_rfl
              (Or.inl (fun h => he ⟨C.r,har',le_rfl,h⟩)) hM ht
            exact (mul_le_mul_of_nonneg_right hδ' hM.le).trans (hg.trans
              (C.bound i (Ico_subset_Ico ha le_rfl hi) hu p (Ico_subset_Ico ha le_rfl hp)))
          exact (mul_nonpos_of_nonneg_of_nonpos hδ₀ (le_of_not_gt hM)).trans C.hH
        linarith only [h,C.average_anti har,mul_nonneg hcoef (sub_nonneg.mpr (C.mono har))]
      linarith only [C.large_travel hL hδ₀ har (lt_of_not_ge ht),C.hH]
  linarith only [chain C.l le_rfl C.ne.le,C.average_total]

end ParticleReview.Shrinking.SeparationChain
