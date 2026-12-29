module

public import ParticleAdaptivePairDrift

/-! # Localized moment bound at a common cut

The terminal difference is evaluated after arbitrary common prefixes.
The depth remainder vanishes at fixed population. The error in passing
from the record to a survivor average has the same small factor ε. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)
variable [NeZero m] {H : ℝ}

/-- G3.40–43 for nearby terminal walks with the same strict mass cut.
The coefficient in front of the integrated next depth is one. -/
theorem pairMaximum_bound (hsel : S.Selects W H)
    {F : Fin m → Point d → ℝ} (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (n : ℕ) (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) (hu : ε ≤ 1)
    {p : ENNReal} (hp : 1 ≤ p) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hsrc : ∀ k, MemLp (S.pairSource W F k ε n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.pairSource W F k ε n H) p (runLaw M.toSamplerData n) ≤ B * ((k:ℝ)+1)^2)
    (he : MemLp (S.pairError W n H) p (runLaw M.toSamplerData n))
    (hc : lpNorm (S.pairError W n H) p (runLaw M.toSamplerData n) ≤ C) :
    MemLp (S.pairMaximum W F 0 ε n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (S.pairMaximum W F 0 ε n H) p (runLaw M.toSamplerData n) ≤
      exp H * (B * (1 + 2*H + H^2 + H) + H*ε*C) := by
  let μ := runLaw M.toSamplerData n
  let U := 2 * sqrt (population n) * (1+H)
  let A (k : ℕ) := S.pairSource W F k ε n H + (H*ε) • S.pairError W n H
  have herr : MemLp ((H*ε) • S.pairError W n H) p μ := he.const_smul _
  have hA (k : ℕ) (ω) : 0 ≤ A k ω := add_nonneg
    (Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
    (mul_nonneg (by positivity : 0 ≤ H*ε) (S.pairError_nonneg W n H ω))
  have hU : 0 ≤ U := by unfold U; positivity
  have hC' : 0 ≤ H*ε*C := by positivity
  have h := lpNorm_le_of_orbit_depth_expansion_order hp μ hH hU hB hC' 0
    (S.pairMaximum W F 0 ε n H) (S.measurable_pairMaximum W hf hb hε hu 0 n hH).aestronglyMeasurable A
    (fun k => (hsrc k).1.add herr)
  suffices h' : MemLp (S.pairMaximum W F 0 ε n H) p μ ∧
      lpNorm (S.pairMaximum W F 0 ε n H) p μ ≤
        exp H * (B * (((0:ℕ):ℝ)+1)^2 + B * (2*H + H^2 + H) + H*ε*C) by
    exact ⟨h'.1,h'.2.trans_eq (by push_cast; ring)⟩
  rw [show B * (((0:ℕ):ℝ)+1)^2 + B * (2*H + H^2 + H) =
    B * ((((0:ℕ):ℝ)+1)^2 + 2*(((0:ℕ):ℝ)+1)*H + H^2 + H) by push_cast; ring]
  apply h
  · intro i
    refine (lpNorm_add_le (hsrc i).1 hp).trans (add_le_add (hsrc i).2 ?_)
    rw [lpNorm_const_smul, Real.nnnorm_of_nonneg (by positivity : 0 ≤ H*ε)]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  · intro k ω
    let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
    have hX : 0 ≤ S.pairMaximum W F 0 ε n H ω :=
      Real.iSup_nonneg fun t => (S.pairRecord_bounds W hf hb hε hu 0 n ω t.2).1
    rw [abs_of_nonneg hX]
    apply ciSup_le
    intro t
    have hw (i : ℕ) : orbitDepthWeight 1 t i ≤ orbitDepthWeight H 1 i := by
      simp only [orbitDepthWeight,one_mul,mul_one]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ t.2.1 t.2.2 i) (by positivity)
    apply (orbit_depth_expansion zero_le_one (fun j => S.pairRecord W F j ε n ω)
      (fun j => A j ω) (fun j s hs => (S.pairRecord_bounds W hf hb hε hu j n ω hs).2)
      (fun j _ hs => S.intervalIntegrable_pairRecord W hf hb hε hu j n ω hs.1)
      (fun j _ hs => S.pairRecord_recursion W hsel hf hb hε hu j n ω hs) 0 k t.2).trans
    exact add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (hA _ _))
      (mul_le_mul_of_nonneg_right (hw k) hU)

/-- A single majorant for all nearby pairs of walks, cuts and times. -/
def pairControl (F : Fin m → Point d → ℝ) (ε : ℝ) (n : ℕ) (H : ℝ) :=
  S.pairMaximum W F 0 ε n H + ε • S.pairError W n H

theorem pairControl_moment (E : S.Envelope H) (hsel : S.Selects W H)
    (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n,
        MemLp (S.pairControl W F ε n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (S.pairControl W F ε n H) p (runLaw M.toSamplerData n) ≤
          K * (sourcePsi ε + sourceRho n + ε) := by
  obtain ⟨B,hB,hs⟩ := S.pairSource_moment_order W E (m := m) p hp hH
  obtain ⟨C,hC,he⟩ := S.pairError_moments W E hsel p hp hH
  let R := 1 + 2*H + H^2 + H
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨exp H * (B*R+H*C) + C,by positivity,?_⟩
  intro F hf hb ε hε hu n
  let r := sourcePsi ε + sourceRho n
  have hr : 0 ≤ r := add_nonneg (sourcePsi_nonneg hε.le) (sourceRho_nonneg n)
  have hp' : 1 ≤ (p : ENNReal) := by exact_mod_cast hp
  obtain ⟨hm,hmax⟩ := S.pairMaximum_bound W hsel hf hb n hH hε hu hp'
    (mul_nonneg hB hr) hC (fun k => ⟨(hs F hf hb k n ε hε hu).1,
      (hs F hf hb k n ε hε hu).2.trans_eq (by unfold r; ring)⟩) (he n).1 (he n).2
  refine ⟨hm.add ((he n).1.const_smul ε), (lpNorm_add_le hm hp').trans ?_⟩
  rw [lpNorm_const_smul,Real.nnnorm_of_nonneg hε.le]
  apply (add_le_add hmax (mul_le_mul_of_nonneg_left (he n).2 hε.le)).trans
  change exp H * (B*r*R + H*ε*C) + ε*C ≤ (exp H * (B*R+H*C) + C)*(r+ε)
  rw [show exp H * (B*r*R + H*ε*C) + ε*C =
    (exp H * (B*R+H*C) + C)*(r+ε) - (exp H*B*R*ε + (exp H*H*C+C)*r) by ring]
  exact sub_le_self _ (by positivity)

end ParticleReview.AdaptiveRule
