module

public import SourceChaining

/-! # Subsample dyadic brackets for a fractional moment estimate

At stride s the bracket at level (j+1)s leaves half the budget
for each of the two endpoints of a link. Taking a power θ with
sθ ≥ 1 restores the original dyadic rate. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview

theorem floor_stride_exists {θ : ℝ} (h : 0 < θ) :
    ∃ s : ℕ, 1 ≤ s ∧ 1 ≤ (s:ℝ)*θ := by
  obtain ⟨s,hs⟩ := exists_nat_ge (1/θ)
  have hp : (0:ℝ) < s := lt_of_lt_of_le (by positivity) hs
  exact ⟨s,by exact_mod_cast hp,(div_le_iff₀ h).mp hs⟩

theorem floor_stride_pow {s : ℕ} {θ x : ℝ} (h : 1 ≤ (s:ℝ)*θ) (hx : 1 ≤ x) :
    (1 / x^s)^θ ≤ 1 / x := by
  have hp : 0 < x := by linarith
  rw [one_div,one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul hp.le]
  exact inv_anti₀ hp (Real.self_le_rpow_of_one_le hx h)

variable {d : ℕ} {ι : Type} {C : ℕ → Type} {M : Model d} {G : ι → Point d → ℝ}
    (A : SourceBrackets M G C) {s : ℕ} (hs : 1 ≤ s)

def floorStride (hs : 1 ≤ s) : SourceBrackets M G (fun j => C ((j+1)*s)) where
  bracket j := A.bracket ((j+1)*s)
  select j := A.select ((j+1)*s)
  covers j := A.covers ((j+1)*s)
  width_le j i := (A.width_le _ _).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hs))))

theorem floorStride_width (hs : 1 ≤ s) (j : ℕ) (i : C ((j+1)*s)) :
    ((floorStride A hs).bracket j i).width M ≤ (1 / ((2:ℝ)^j)^s)/2 := by
  refine (A.width_le _ _).trans ?_
  rw [add_mul,one_mul,pow_add,pow_mul,div_div]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (by positivity))

theorem floorStride_link (hs : 1 ≤ s) (k : ℕ)
    (j : C ((k+1+1)*s) × C ((k+1)*s)) :
    lpNorm ((floorStride A hs).link k j) 2 M.prior ≤ 1 / ((2:ℝ)^k)^s := by
  let B' := floorStride A hs
  change lpNorm (B'.link k j) 2 M.prior ≤ _
  classical
  by_cases h : ∃ i, B'.select (k+1) i = j.1 ∧ B'.select k i = j.2
  · simp only [SourceBrackets.link,ite_eq_left h]
    obtain ⟨i,hi,hj⟩ := h
    let F := B'.bracket (k+1) j.1
    let B := B'.bracket k j.2
    have hf : F.Contains (G i) := by simpa only [F,hi] using B'.covers (k+1) i
    have hb : B.Contains (G i) := by simpa only [B,hj] using B'.covers k i
    let W (b : WordBracket d) := fun x => b.upper x - b.lower x
    have hm (b : WordBracket d) : MemLp (W b) 2 M.prior := b.memLp_width M
    have he (x) : ‖(F.lower-B.lower) x‖ ≤ (W F + W B) x := by
      change |F.lower x - B.lower x| ≤ F.upper x - F.lower x + (B.upper x - B.lower x)
      have ⟨ha,hc⟩ := hf x
      have ⟨hd,he⟩ := hb x
      apply abs_le.mpr
      constructor <;> linarith
    calc
      _ ≤ lpNorm (W F + W B) 2 M.prior := lpNorm_mono_real ((hm F).add (hm B)) he
      _ ≤ F.width M + B.width M := lpNorm_add_le (hm F) (by norm_num)
      _ ≤ (1 / ((2:ℝ)^(k+1))^s)/2 + (1 / ((2:ℝ)^k)^s)/2 :=
        add_le_add (floorStride_width A hs _ _) (floorStride_width A hs _ _)
      _ ≤ _ := by
        have h : 1 / ((2:ℝ)^(k+1))^s ≤ 1 / ((2:ℝ)^k)^s :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega)) _)
        linarith
  · simp only [SourceBrackets.link,ite_eq_right h]
    simp

end ParticleReview
