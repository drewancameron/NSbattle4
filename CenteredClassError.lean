module

public import HigherCutoffMoments
public import HigherAtomMoments

/-! # The integrated error for a class with small prior mean (G4.28, G4.31) -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- The error term of G4.28 on one original run. The time strip is integrated for each fixed
test before taking the supremum over tests in the class. -/
def centeredClassError (M : Model d) (n : ℕ) (H a B : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  let N := population n
  let Q := scaledCurrentCutoffGrid M n H ω
  let α := historicalAtomMaximum M n ⌈N*H⌉₊ ω
  2*exp (2*H)*a*(Q + 1/sqrt N) +
    B*(H*exp (2*H)*Q^2/(2*sqrt N) + H*(sqrt N*α) + 6*H/sqrt N)

/-- Hölder in the form used for the square of the cutoff and the random-cutoff complement. -/
theorem lpNorm_mul_four_four_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (f*g) 2 μ ∧ lpNorm (f*g) 2 μ ≤ lpNorm f 4 μ * lpNorm g 4 μ := by
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h
  rw [ENNReal.toReal_mul] at h'
  exact ⟨hf.mul hg, h'⟩

/-- G4.31. The quadratic cutoff term uses order four on the same physical
row; the historical atom contributes the logarithmic term. -/
theorem centeredClassError_moment (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (ε : ℝ),
      MemLp (centeredClassError M n H (2*ε^2) 2) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (centeredClassError M n H (2*ε^2) 2) 2 (runLaw M.toSamplerData n) ≤
        C*(ε^2+(1+log (population n))/sqrt (population n)) := by
  obtain ⟨C₂,hC₂,h₂⟩ := scaledCurrentCutoff_moments_order M 2 (by decide) hH
  obtain ⟨C₄,hC₄,h₄⟩ := scaledCurrentCutoff_moments_order M 4 (by decide) hH
  let rateH := copyExponent (2*H+1)
  have hrate : 0 < rateH := copyExponent_pos (by positivity)
  let K := (log (2*H+3)+2)/rateH
  have hlogH : 0 ≤ log (2*H+3) := log_nonneg (by linarith)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let b := 4*exp (2*H)*(C₂+1)
  let c := H*exp (2*H)*C₄^2 + 2*H*K + 12*H
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨b+c, add_nonneg hb hc, ?_⟩
  intro n ε
  let N := population n
  let μ := runLaw M.toSamplerData n
  let u := 1/sqrt N
  let v := (1+log N)/sqrt N
  have hN : 1 ≤ N := by dsimp [N,population]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : 1 ≤ sqrt N := by simpa using sqrt_le_sqrt hN
  have hs' : 0 < sqrt N := zero_lt_one.trans_le hs
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u ≤ 1 := (div_le_one hs').mpr hs
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith [log_nonneg hN]) hs'.le
  have hv := hu.trans huv
  let Q := scaledCurrentCutoffGrid M n H
  let A := fun ω => sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω
  have hm₂ : MemLp Q 2 μ := (h₂ n).2.2.1
  have hm₄ : MemLp Q 4 μ := (h₄ n).2.2.1
  obtain ⟨hmQ,hQQ⟩ := lpNorm_mul_four_four_le hm₄ hm₄
  have hb₄ : lpNorm Q 4 μ ≤ C₄ := (h₄ n).2.2.2
  have hQ : lpNorm (Q*Q) 2 μ ≤ C₄^2 := hQQ.trans (by
    simpa only [sq] using mul_le_mul_of_nonneg hb₄ hb₄ lpNorm_nonneg hC₄)
  have hA : MemLp A 2 μ := (lpNorm_scaled_historicalAtomMaximum_le_order M n 2 (by decide) hH).1
  have hKA : lpNorm A 2 μ ≤ K*v := by
    apply (lpNorm_scaled_historicalAtomMaximum_le_log_order M n 2 (by decide) hH).trans
    change (log N / sqrt N + (log (2*H+3)+2)/sqrt N)/rateH ≤ _
    dsimp [K,v]
    field_simp [hrate.ne',hs'.ne']
    nlinarith [log_nonneg hN, mul_nonneg hlogH (log_nonneg hN)]
  let X := (4*exp (2*H)*ε^2) • (Q + fun _ => u)
  let Y := (H*exp (2*H)*u) • (Q*Q)
  let Z := (2*H) • A
  let D := fun _ : Noise M.toSamplerData n => 12*H*u
  have hx : MemLp X 2 μ := (hm₂.add (memLp_const u)).const_smul _
  have hy : MemLp Y 2 μ := hmQ.const_smul _
  have hz : MemLp Z 2 μ := hA.const_smul _
  have hd : MemLp D 2 μ := memLp_const _
  have he : centeredClassError M n H (2*ε^2) 2 = X+Y+Z+D := by
    funext ω
    simp only [centeredClassError, X,Y,Z,D,A,Q,u,N,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    ring
  rw [he]
  refine ⟨((hx.add hy).add hz).add hd, ?_⟩
  have bx : lpNorm X 2 μ ≤ b*ε^2 := by
    have hcoef : 0 ≤ 4*exp (2*H)*ε^2 := by positivity
    dsimp only [X]
    rw [lpNorm_const_smul,Real.nnnorm_of_nonneg hcoef]
    have h := lpNorm_add_le (g := fun _ => u) hm₂ (by norm_num)
    have hconst : lpNorm (fun _ : Noise M.toSamplerData n => u) 2 μ = u := by simp [Real.norm_of_nonneg hu]
    rw [hconst] at h
    calc
      _ ≤ (4*exp (2*H)*ε^2)*(C₂+1) := by
        apply mul_le_mul_of_nonneg_left _ hcoef
        exact h.trans (add_le_add (h₂ n).2.2.2 hu')
      _ = _ := by dsimp [b]; ring
  have by' : lpNorm Y 2 μ ≤ H*exp (2*H)*C₄^2*v := by
    dsimp only [Y]
    rw [lpNorm_const_smul,Real.nnnorm_of_nonneg (by positivity)]
    calc
      _ ≤ (H*exp (2*H)*u)*C₄^2 := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = H*exp (2*H)*C₄^2*u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left huv (by positivity)
  have bz : lpNorm Z 2 μ ≤ 2*H*K*v := by
    dsimp only [Z]
    rw [lpNorm_const_smul,Real.nnnorm_of_nonneg (by positivity)]
    change 2*H*lpNorm A 2 μ ≤ _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hKA (by positivity : 0 ≤ 2*H)
  have bd : lpNorm D 2 μ ≤ 12*H*v := by
    simpa [D,Real.norm_of_nonneg (show 0 ≤ 12*H*u by positivity)] using
      mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ 12*H)
  have hs₁ := lpNorm_add_le (g := D) ((hx.add hy).add hz) (by norm_num)
  have hs₂ := lpNorm_add_le (g := Z) (hx.add hy) (by norm_num)
  have hs₃ := lpNorm_add_le (g := Y) hx (by norm_num)
  change _ ≤ (b+c)*(ε^2+v)
  have hcv : H*exp (2*H)*C₄^2*v + 2*H*K*v + 12*H*v = c*v := by dsimp [c]; ring
  nlinarith only [hs₁, hs₂, hs₃, bx, by', bz, bd, hcv, mul_nonneg hb hv, mul_nonneg hc (sq_nonneg ε)]

end NestedSampling
