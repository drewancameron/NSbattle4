module

public import ParticleLateCriticalDrift

/-! # The contraction coefficient for inner-cut drift

The fixed start of the late analysis is chosen so that its mass
times the walk constant is at most one half. The intermediate
volume dominates both the square root of the cut and the inverse
square root of population.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking.Small
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {n j k K : ℕ}
    {a η C A B D P : ℝ} {E : Set (Noise M.toSamplerData n)}
    {f : Point d → ℝ}

def lateConstant (C A D : ℝ) := 2*D + 6 + 8*C*A + 8*C

theorem cost_scale {N R v : ℝ} (hR : 0 < R) (hN : R^2 = N)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hη : 0 < η) (he : η ≤ 1) (haη : a ≤ η^2) (hn : 1/N ≤ η^2)
    (hv : v ≤ 1) (hc : v * C ≤ 1/2) :
    D * Real.sqrt (a + 1/N) + R *
      ((v * (2/N + C * (B/R + η * (A/R + A/R))) + 2*η*C * (1 * (A/R + 2/N))) +
       (η * (2/N + C * (A/R + A/R)) + C * (2*η * (A/R + 2/N)))) + 2/R ≤
      lateConstant C A D * η + B/2 := by
  have hN0 : 0 < N := hN ▸ sq_pos_of_pos hR
  have hx : 2/R ≤ 2*η := by
    have hw : 1/R ≤ η := by
      apply (sq_le_sq₀ (by positivity) hη.le).mp
      rwa [div_pow,one_pow,hN]
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hw zero_le_two
  have hs : Real.sqrt (a + 1/N) ≤ 2*η :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith [sq_nonneg η]⟩
  have hr : R * (2/N) = 2/R := by rw [← hN]; field_simp
  simp only [mul_add R,mul_left_comm R v,mul_left_comm R (2*η*C),mul_left_comm R η,
    mul_left_comm R C,mul_left_comm R (2*η),mul_left_comm R 1,hr,mul_div_cancel₀ _ hR.ne']
  have hx' : 2/R ≤ 2 := hx.trans (by linarith)
  have hq := mul_le_mul_of_nonneg_left hs hD
  have h1 := mul_le_mul_of_nonneg_right hv (show 0 ≤ 2/R by positivity)
  have h2 := mul_le_mul_of_nonneg_right hv (show 0 ≤ C * (η * (A+A)) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hc hB
  have h4 := mul_le_mul_of_nonneg_left hx' (show 0 ≤ η*C by positivity)
  have h5 := mul_le_mul_of_nonneg_left hx' hη.le
  unfold lateConstant
  linarith only [hq,h1,h2,h3,h4,h5,hx]

def scale (M : Model d) (n : ℕ) (a : ℝ) :=
  sourcePsi (wordDifferenceRadius M 1 (2*a)) + sourceRho n

theorem scale_nonneg (M : Model d) (n : ℕ) (a : ℝ) : 0 ≤ scale M n a :=
  add_nonneg (sourcePsi_nonneg (wordDifferenceRadius_nonneg ..)) (sourceRho_nonneg _)

theorem prefix_bound (S : RefreshSchedule M) (h : S.Reversible) (l : ℕ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (n : ℕ) {a : ℝ}, 0 < a → a ≤ r l / 2 →
    ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
    (∀ x, a ≤ M.mass x → f x = 0) →
    ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
      lpNorm U 2 (runLaw M.toSamplerData n) ≤ P * scale M n a ∧ ∀ ω, ∀ i ≤ completed n l,
        Real.sqrt (population n) * |gridTotal S f n ω i - ∫ x, f x ∂M.prior| ≤ U ω := by
  have hl : 0 ≤ (l:ℝ) := Nat.cast_nonneg _
  obtain ⟨C,hC,hc⟩ := S.wordDifferenceRecord_modulus (m := 1) h hl
  refine ⟨20*C,by positivity,?_⟩
  intro n a ha he f hf bf hs
  have ha' : a ∈ Icc (0:ℝ) 1 :=
    ⟨ha.le,he.trans ((half_le_self (Real.exp_pos _).le).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)))⟩
  have hm {g : Point d → ℝ} (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1) :
      L2Cap (runLaw M.toSamplerData n)
        (S.wordRecordModulus (fun _ : Fin 1 => g) 1 n l (2*a)) (4*C * scale M n a) := by
    have hx := hc (fun _ : Fin 1 => g) (fun _ => hg) (fun _ => bg) 1 n (2*a) (by positivity)
    exact ⟨_,hx.1,hx.2.trans_eq (by unfold scale; push_cast; ring),fun _ => le_rfl⟩
  obtain ⟨U,hu,hb,hh⟩ := (hm hf bf).add ((hm (rankMark_measurable M a)
    (rankMark_bound M a)).mul (by norm_num : (0:ℝ) ≤ 4))
  exact ⟨U,hu,hb.trans_eq (by ring),fun ω i hi =>
    (inner_total_modulus S hf bf hs ha' (by linarith : a < 2*a) hl he ω hi).trans (hh ω)⟩

end ParticleReview.Shrinking.Small
