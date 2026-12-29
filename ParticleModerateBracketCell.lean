module

public import ParticleModerateBracketPrediction
public import BackwardBirthBracket
import all BorelBirthBracket

/-! # Predictable covariance on the right-endpoint grid

Approximate the compact time interval by a finite set of test pairs.
Uniform concentration of ordinary predictions handles the finite family.
The argument also covers the final partial cell.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ} {H ε : ℝ}

theorem covariance (M : Model d) (hH : 0 ≤ H) (f g : Point d → ℝ)
    (hf : Measurable f) (hg : Measurable g) {B : ℝ}
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ B) (hε : 0 < ε) :
    ∀ᶠ z in exponentialRows M, ∀ t ∈ Icc 0 H,
      |testCov (fluidLiveMean M t) f g -
        birthPredictableCov M.toSamplerData z.1 (completed z.1 t) f g z.2| < ε := by
  have hB := (abs_nonneg _).trans (bf 0)
  have bfg (x) : |(f*g) x| ≤ B*B := (abs_mul _ _).trans_le
    (mul_le_mul (bf x) (bg x) (abs_nonneg _) hB)
  let η := ε/(2+2*B)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [prediction M hH f hf ⟨_,bf⟩ hη,prediction M hH g hg ⟨_,bg⟩ hη,
    prediction M hH (f*g) (hf.mul hg) ⟨_,bfg⟩ hη] with z h₁ h₂ h₃
  intro t ht
  let A := fluidLiveMean M t
  let D := M.toSamplerData
  let Q := survivorBirthMean D (live D z.1 z.2 (completed z.1 t)) (z.2.2 (completed z.1 t)).1
  have hp : |Q f*Q g - A f*A g| ≤ B*η+η*B := by
    rw [show Q f*Q g - A f*A g = Q f*(Q g-A g)+(Q f-A f)*A g by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul (abs_survivorBirthMean_le D _ _ _ bf) (h₂ t ht).le
      (abs_nonneg _) hB) (mul_le_mul (h₁ t ht).le (abs_fluidMean_borel_le M ht.1 bg)
        (abs_nonneg _) hη.le)
  rw [abs_sub_comm]
  change |(Q (f*g)-Q f*Q g)-(A (f*g)-A f*A g)| < _
  rw [show (Q (f*g)-Q f*Q g)-(A (f*g)-A f*A g) =
    (Q (f*g)-A (f*g))-(Q f*Q g-A f*A g) by ring]
  exact (abs_sub _ _).trans_lt ((add_lt_add_of_lt_of_le (h₃ t ht) hp).trans
    (by linarith only [hη,show η*(2+2*B) = ε from div_mul_cancel₀ _ (by positivity)]))

private theorem right_dist (n : ℕ) (t : ClockInterval H) :
    dist (min H (((completed n t + 1 : ℕ):ℝ)/population n)) (t:ℝ) ≤ 1/population n := by
  have hN : 0 < population n := by unfold population; positivity
  have h₁ : (completed n t:ℝ) ≤ population n*t := Nat.floor_le (mul_nonneg hN.le t.2.1)
  have h₂ : population n*t < (completed n t:ℝ)+1 := Nat.lt_floor_add_one _
  rw [Real.dist_eq,Nat.cast_succ]
  have h : (t:ℝ) ≤ ((completed n t:ℝ)+1)/population n :=
    (le_div_iff₀' hN).mpr h₂.le
  rw [abs_of_nonneg (sub_nonneg.mpr (le_min t.2.2 h)),sub_le_iff_le_add]
  apply (min_le_right ..).trans
  rw [div_le_iff₀' hN,mul_add,mul_div_cancel₀ _ hN.ne']
  linarith

theorem covariance_cell (M : Model d) (hH : 0 ≤ H) (f g : ℝ → Point d → ℝ)
    (hf : ∀ s ∈ Icc 0 H, Measurable (f s)) (hg : ∀ s ∈ Icc 0 H, Measurable (g s))
    {B : ℝ} (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B)
    (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) (hε : 0 < ε) :
    ∀ᶠ z in exponentialRows M, ∀ t : ClockInterval H,
      let k := completed z.1 t
      let u := min H (((k+1 : ℕ):ℝ)/population z.1)
      |testCov (fluidLiveMean M t) (f t) (g t) -
        birthPredictableCov M.toSamplerData z.1 k (f u) (g u) z.2| ≤ ε := by
  classical
  have hB := (abs_nonneg _).trans (bf 0 ⟨le_rfl,hH⟩ 0)
  let η := ε/(16*B+4)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨a,ha,fa⟩ := uf η hη
  obtain ⟨b,hb,gb⟩ := ug η hη
  let ρ := min a b
  have hρ : 0 < ρ := lt_min ha hb
  obtain ⟨S,hS,hfin,hcover⟩ := finite_cover_balls_of_compact
    (isCompact_Icc (α := ℝ) (a := 0) (b := H)) (half_pos hρ)
  let : Finite S := hfin.to_subtype
  have hs := eventually_all.mpr (fun c : S => covariance M hH (f c) (g c)
    (hf c (hS c.2)) (hg c (hS c.2)) (bf c (hS c.2)) (bg c (hS c.2)) (half_pos hε))
  filter_upwards [hs,((population_atTop M).const_div_atTop 1).eventually_lt_const
    (half_pos hρ)] with z hz hn
  intro t k u
  obtain ⟨c,hcS,htc⟩ := Set.mem_iUnion₂.mp (hcover t.2)
  have hc := hS hcS
  have hd : dist (t:ℝ) c < ρ/2 := htc
  have ht := hd.trans (half_lt_self hρ)
  have hN : 0 < population z.1 := by unfold population; positivity
  have hu : u ∈ Icc 0 H := ⟨le_min hH (by positivity),min_le_left ..⟩
  have hud : dist u c < ρ := (dist_triangle _ (t:ℝ) _).trans_lt
    ((add_lt_add ((right_dist z.1 t).trans_lt hn) hd).trans_eq (add_halves ρ))
  let A s := testCov (fluidLiveMean M t) (f s) (g s)
  let Q s := birthPredictableCov M.toSamplerData z.1 k (f s) (g s) z.2
  have h₁ : |A t - A c| ≤ 4*B*η := abs_fluidCov_sub_le M t.2.1
    (hf _ t.2) (hg _ t.2) (hf _ hc) (hg _ hc) hB hη.le
    (bf _ t.2) (bg _ t.2) (bf _ hc) (bg _ hc)
    (fa _ t.2 _ hc (lt_min_iff.mp ht).1) (gb _ t.2 _ hc (lt_min_iff.mp ht).2)
  have h₂ : |A c - Q c| < ε/2 := hz ⟨c,hcS⟩ t t.2
  have h₃ : |Q u - Q c| ≤ 4*B*η := abs_birthPredictableCov_sub_le _ _ _ _
    (hf _ hu) (hg _ hu) (hf _ hc) (hg _ hc) hB hη.le
    (bf _ hu) (bg _ hu) (bf _ hc) (bg _ hc)
    (fa _ hu _ hc (lt_min_iff.mp hud).1) (gb _ hu _ hc (lt_min_iff.mp hud).2)
  rw [abs_sub_comm] at h₃
  change |A t - Q u| ≤ ε
  have heq : η*(16*B+4) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [h₁,h₂,h₃,hη,heq,abs_sub_le (A t) (A c) (Q u),abs_sub_le (A c) (Q c) (Q u)]

end ParticleReview.Moderate
