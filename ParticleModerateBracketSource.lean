module

public import ParticleModerateBracketWords
public import ParticleModerateScale

/-! # Word source estimates at moderate speeds -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Moderate
variable {d : ℕ} {h : ℕ → ℝ} {p : ℕ → ℕ} {H : ℝ}

theorem Scale.order_small (hh : Scale h)
    (hp' : ∀ᶠ n in atTop, (p n : ℝ) ≤ 4 * h n ^ 2) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n in atTop, x * (p n:ℝ) ≤ population n := by
  have hs : Tendsto (fun n => (h n / sqrt (population n))^2) atTop (𝓝 0) := by
    simpa using hh.small.pow 2
  filter_upwards [hp',hs.eventually_lt_const (by positivity : 0 < 1/(4*x))] with n hn ht
  have hN : 0 < population n := by unfold population; positivity
  rw [div_pow,Real.sq_sqrt hN.le,div_lt_div_iff₀ hN (by positivity)] at ht
  linarith only [mul_le_mul_of_nonneg_left hn hx.le,ht]

theorem Scale.resolution_atTop (hh : Scale h) (hp : ∀ n, 0 < p n)
    (hp' : ∀ᶠ n in atTop, (p n : ℝ) ≤ 4 * h n ^ 2) :
    Tendsto (fun n => resolution n (p n)) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [hh.order_small hp' (by positivity : 0 < (k:ℝ)+2)] with n hn
  have hp' : 0 < (p n:ℝ) := by exact_mod_cast hp n
  have hf : k + 2 ≤ ⌊population n / (p n:ℝ)⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact (le_div_iff₀ hp').mpr hn
  exact Nat.le_sub_of_add_le hf

private theorem sqrt_order {p : ℕ} {x : ℝ} (hx : 0 < x) (hp : (p:ℝ) ≤ 4 * x ^ 2) :
    sqrt p ≤ 2*x := Real.sqrt_le_iff.mpr ⟨by positivity,by linarith⟩

theorem source_orbit (M : Model d) (hh : Scale h) (hH : 0 ≤ H)
    (hp : ∀ n, 0 < p n) (hp' : ∀ᶠ n in atTop, (p n : ℝ) ≤ 4 * h n ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (F : Fin 2 → Point d → ℝ),
      (∀ i, Measurable (F i)) → (∀ i x, |F i x| ≤ 1) → ∀ k,
      lpNorm (wordOrbitSource M F k n H) (p n) (runLaw M.toSamplerData n) ≤
        B*h n*((k:ℝ)+1)^2 := by
  obtain ⟨B,hB,hb⟩ := orbit_moment (m := 2) M hH
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [hh.order_small hp' two_pos,hh.pos,hp'] with n hn hh' hn'
  intro F hF bf k
  apply (hb n (p n) (hp n) hn F hF bf k).2.trans
  rw [show 2*B*h n = B*(2*h n) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_order hh' hn') hB)
    (sq_nonneg _)

theorem source_difference (M : Model d) (hh : Scale h) (hH : 0 ≤ H)
    (hp : ∀ n, 0 < p n) (hp' : ∀ᶠ n in atTop, (p n : ℝ) ≤ 4 * h n ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ (F : Fin 1 → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (δ : ℝ), 0 < δ → ∀ j : ℕ,
      lpNorm (wordDifferenceSource M F 1 j δ n H) (p n) (runLaw M.toSamplerData n) ≤
        B*h n*(sourcePsi (wordDifferenceRadius M 1 δ)+ε)*((j:ℝ)+1)^2 := by
  obtain ⟨B,hB,hb⟩ := difference_moment (m := 1) M hH
  refine ⟨8*B,by positivity,?_⟩
  intro ε hε
  filter_upwards [hh.order_small hp' two_pos,hh.pos,hp',
    (tendsto_sourceRho.comp (hh.resolution_atTop hp hp')).eventually_lt_const hε]
    with n hn hh' hn' hr
  intro F hF bf δ hδ j
  apply (hb n (p n) (hp n) hn F hF bf 1 j δ hδ.le).2.trans
  have hψ := sourcePsi_nonneg (wordDifferenceRadius_nonneg M 1 δ)
  have hρ := sourceRho_nonneg (resolution n (p n))
  have hj : (1:ℕ)+(j:ℝ)+1 ≤ 2*((j:ℝ)+1) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hr' : sourceRho (resolution n (p n)) ≤ ε := hr.le
  calc
    _ ≤ B*(2*h n)*(sourcePsi (wordDifferenceRadius M 1 δ)+ε)*(2*((j:ℝ)+1))^2 := by
      have hs := sqrt_order hh' hn'
      gcongr
    _ = _ := by ring

end ParticleReview.Moderate
