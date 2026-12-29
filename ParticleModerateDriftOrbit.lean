module

public import HigherCutoffMoments
public import ParticleModerateScale

/-! # High moments of word records on a moderate scale

The historical atom costs order (log N + p) / √N, which is negligible
relative to h even at moment orders proportional to h².
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ} {h : ℕ → ℝ} {H : ℝ} {p : ℕ → ℕ}

def order (h : ℕ → ℝ) (n : ℕ) : ℕ := ⌊h n ^ 2⌋₊ + 1

theorem order_pos (h : ℕ → ℝ) (n : ℕ) : 0 < order h n := Nat.succ_pos _

theorem order_ge (h : ℕ → ℝ) (n : ℕ) : h n ^ 2 ≤ (order h n : ℝ) := by
  simpa [order] using (Nat.lt_floor_add_one (h n ^ 2)).le

theorem Scale.order_le (hh : Scale h) :
    ∀ᶠ n in atTop, (order h n : ℝ) ≤ 2 * h n ^ 2 := by
  filter_upwards [hh.speed.eventually (eventually_ge_atTop 1)] with n hn
  simp only [order, Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le (sq_nonneg (h n))]

def Orbital (M : Model d) (h : ℕ → ℝ) (H : ℝ) : Prop :=
  ∀ {p : ℕ → ℕ}, (∀ n, 0 < p n) → (∀ᶠ n in atTop, (p n : ℝ) ≤ 4 * h n ^ 2) →
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (F : Fin 2 → Point d → ℝ),
    (∀ i, Measurable (F i)) → (∀ i x, |F i x| ≤ 1) → ∀ k,
      lpNorm (wordOrbitSource M F k n H) (p n) (runLaw M.toSamplerData n) ≤ B*h n*((k:ℝ)+1)^2

def scaledAtom (M : Model d) (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * historicalAtomMaximum M n ⌈population n*H⌉₊ ω

open Real in
theorem atom_limit (M : Model d) (hh : Scale h) (hH : 0 ≤ H)
    (hp : ∀ n, 0 < p n) (hp' : ∀ᶠ n in atTop, (p n : ℝ) ≤ 4 * h n ^ 2) :
    Tendsto (fun n => lpNorm (scaledAtom M H n) (p n) (runLaw M.toSamplerData n) / h n)
      atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n => log (population n)/sqrt (population n)) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp hN
  have hc : Tendsto (fun n => log (2*H+3)/sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  have hlim := (((hlog.add hc).div_atTop hh.grow).add
    (hh.small.const_mul 4)).div_const (copyExponent (2*H+1))
  simp only [mul_zero,add_zero,zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hh.pos] with n hn using div_nonneg lpNorm_nonneg hn.le
  filter_upwards [hh.pos,hp'] with n hn hpn
  refine (div_le_div_of_nonneg_right (lpNorm_scaled_historicalAtomMaximum_le_log_order
    M n (p n) (hp n) hH) hn.le).trans ?_
  rw [div_right_comm _ (copyExponent _)]
  apply div_le_div_of_nonneg_right _ (copyExponent_pos (by positivity)).le
  have hs : 0 < sqrt (population n) := by unfold population; positivity
  rw [add_div (log (2*H+3)), ← add_assoc, add_div _ ((p n:ℝ)/_)]
  apply add_le_add le_rfl
  field_simp
  linarith

theorem record_orbit_two (M : Model d) (hh : Scale h) (hH : 0 ≤ H)
    (hs : Orbital M h H) (hp : ∀ n, 0 < p n)
    (hp' : ∀ᶠ n in atTop, (p n : ℝ) ≤ 4 * h n ^ 2) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ n in atTop, ∀ (F : Fin 2 → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (i₁ : Fin 2), F i₁ = (fun _ => 1) → ∀ k,
        let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F k n ω t
        MemLp X (p n) (runLaw M.toSamplerData n) ∧
        lpNorm X (p n) (runLaw M.toSamplerData n) ≤ W*h n*((k:ℝ)+1)^2 := by
  obtain ⟨B,hB,hsrc⟩ := hs hp hp'
  let a := wordOrbitDriftCoefficient H * H
  have bpos : 0 ≤ wordOrbitDriftCoefficient H := by unfold wordOrbitDriftCoefficient; positivity
  have ha : 0 ≤ a := mul_nonneg bpos hH
  refine ⟨Real.exp a * (B*(1+2*a+a^2+a)+2*H), by positivity, ?_⟩
  filter_upwards [hsrc,hh.pos,hh.grow.eventually (eventually_ge_atTop (3/Real.sqrt 2)),
    (atom_limit M hh hH hp hp').eventually (gt_mem_nhds zero_lt_one)] with n hs' hn h3 hA
  intro F hF hb i₁ h₁ k X
  have ha' : lpNorm (scaledAtom M H n) (p n) (runLaw M.toSamplerData n) ≤ h n := by
    exact (div_lt_one hn).mp hA |>.le
  obtain ⟨hm,he⟩ := wordOrbitDriftError_moments_of_atom M n (p n) (hp n) hH
    ⟨(lpNorm_scaled_historicalAtomMaximum_le_order M n (p n) (hp n) hH).1,ha'⟩
  have he' : lpNorm (wordOrbitDriftError M n H) (p n) (runLaw M.toSamplerData n) ≤ 2*H*h n :=
    he.trans (by nlinarith)
  obtain ⟨_,_,hmem'⟩ := wordOrbitSource_uniform_order (m := 2) M (p n) (hp n) hH
  obtain ⟨hmem,hn'⟩ := wordOrbitRecord_moment_of_recursion_order
    (by exact_mod_cast hp n : 1 ≤ (p n:ENNReal)) M hF hb n hH bpos (mul_nonneg hB hn.le)
    (by positivity : 0 ≤ 2*H*h n) _ hm he' (wordOrbitDriftError_nonneg M n hH)
    (fun j => ⟨(hmem' F hF hb j n).1,hs' F hF hb j⟩)
    (fun j ω _ ht => intervalIntegrable_wordOrbitRecord M hF hb j n ω ht.1)
    (fun j ω _ ht => wordOrbitRecord_drift_recursion M hF hb i₁ h₁ j n ω ht) k
  refine ⟨hmem,hn'.trans ?_⟩
  rw [show Real.exp a * (B*(1+2*a+a^2+a)+2*H)*h n =
    Real.exp a * (B*h n*(1+2*a+a^2+a)+2*H*h n) by ring,
    mul_assoc (Real.exp a), add_mul _ (2*H*h n), mul_assoc (B*h n)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos a).le
  have h₁' : 1 ≤ ((k:ℝ)+1)^2 := one_le_pow₀ (by simp)
  have h₂ : (k:ℝ)+1 ≤ ((k:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  apply add_le_add (mul_le_mul_of_nonneg_left _ (mul_nonneg hB hn.le))
    (le_mul_of_one_le_right (by positivity) h₁')
  rw [add_mul _ a (((k:ℝ)+1)^2), add_mul _ (a^2), add_mul 1, one_mul]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left h₂ (by positivity)))
    (le_mul_of_one_le_right (sq_nonneg _) h₁')) (le_mul_of_one_le_right ha h₁')

theorem record_orbit (M : Model d) (hh : Scale h) (hH : 0 ≤ H)
    (hs : Orbital M h H) (hp : ∀ n, 0 < p n)
    (hp' : ∀ᶠ n in atTop, (p n : ℝ) ≤ 4 * h n ^ 2) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ n in atTop, ∀ (F : Fin 1 → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k,
        let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F k n ω t
        MemLp X (p n) (runLaw M.toSamplerData n) ∧
        lpNorm X (p n) (runLaw M.toSamplerData n) ≤ W*h n*((k:ℝ)+1)^2 := by
  obtain ⟨W,hW,hword⟩ := record_orbit_two M hh hH hs hp hp'
  refine ⟨W,hW,?_⟩
  filter_upwards [hword] with n hn
  exact fun _ hf hb k => wordOrbitRecord_moment_of_adjoin_one M hf hb k n hH
    (fun G hg hbg h₀ => hn G hg hbg 0 h₀ k)

end ParticleReview.Moderate
