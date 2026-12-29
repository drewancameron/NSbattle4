module

public import ParticleModerateBracketChain
import all WordDifferenceSource

/-! # Growing moment estimates for original Gaussian word classes -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Moderate

variable {d m : ℕ}

/-- Resolution index used only in the deterministic estimate. -/
def resolution (n p : ℕ) : ℕ := ⌊population n / p⌋₊ - 2

theorem resolution_bounds {n p : ℕ} (hp : 0 < p)
    (hle : 2 * (p:ℝ) ≤ population n) :
    (p:ℝ)*population (resolution n p) ≤ population n ∧
      population n ≤ 2*((p:ℝ)*population (resolution n p)) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  let r := population n / p
  have hr : 2 ≤ r := (le_div_iff₀ hp').mpr hle
  have hr' : 2 ≤ ⌊r⌋₊ := Nat.le_floor (by simpa using hr)
  have he : population (resolution n p) = (⌊r⌋₊:ℝ) := by
    change ((⌊r⌋₊-2:ℕ):ℝ)+2 = _
    rw [Nat.cast_sub hr']
    norm_num
  rw [he]
  constructor
  · exact (le_div_iff₀' hp').mp (Nat.floor_le (by linarith : 0 ≤ r))
  · rw [show 2*((p:ℝ)*⌊r⌋₊) = p*(2*(⌊r⌋₊:ℝ)) by ring,← div_le_iff₀' hp']
    change r ≤ _
    linarith [Nat.lt_floor_add_one r]

theorem orbit_moment [NeZero m] (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n p : ℕ), 0 < p → 2 * (p:ℝ) ≤ population n →
      ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k,
        MemLp (wordOrbitSource M F k n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (wordOrbitSource M F k n H) p (runLaw M.toSamplerData n) ≤
          B*sqrt p*((k:ℝ)+1)^2 := by
  obtain ⟨R,hR⟩ := sourceRho_bddAbove
  have hR' : 0 ≤ R := (sourceRho_nonneg 0).trans (hR (mem_range_self 0))
  let c := localizedSourceConstant M H 1
  let w := fullWordEntropyConstant M m
  have hc : 0 ≤ c := localizedSourceConstant_nonneg M hH _
  have hw : 1 ≤ w := one_le_fullWordEntropyConstant M m
  refine ⟨2 * c * (1+R) * w, by positivity, ?_⟩
  intro n p hp hle F hF hb k
  let u := resolution n p
  obtain ⟨hu,hu'⟩ := resolution_bounds hp hle
  let v := w*((k:ℝ)+1)^2
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le hw (one_le_pow₀ (by simp))
  have hv' : 0 ≤ v := zero_le_one.trans hv
  have hsv : sqrt v ≤ v := Real.sqrt_le_iff.mpr ⟨hv', by nlinarith⟩
  have prop := wordOrbitTest_properties M hF hb (k := k)
  obtain ⟨hm,hh⟩ := chain_moment (fullWordSourceBrackets M F k hF hb) n p u hp hu hu' hH
    (fun i => (prop i).1) (σ := 1) (fun i =>
      (lpNorm_mono_real (memLp_const (1:ℝ)) (prop i).2).trans_eq (by simp))
    le_rfl hv (fun j => fullWordTemplate_log_card M m k j (Nat.pos_of_ne_zero (NeZero.ne m)))
    (measurable_wordOrbitSource M hF hb k n hH)
  refine ⟨hm, hh.trans ?_⟩
  simp only [sourcePsi, log_one, sub_zero, sqrt_one, mul_one]
  change 2*sqrt p*(c*(sqrt v + v*sourceRho u)) ≤ _
  calc
    _ ≤ 2*sqrt p*(c*(v + v*R)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add hsv (mul_le_mul_of_nonneg_left (hR (mem_range_self u)) hv')) hc) (by positivity)
    _ = _ := by unfold v; ring

theorem difference_moment [NeZero m] (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n p : ℕ), 0 < p → 2 * (p:ℝ) ≤ population n →
      ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (k j : ℕ) (δ : ℝ), 0 ≤ δ →
        MemLp (wordDifferenceSource M F k j δ n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (wordDifferenceSource M F k j δ n H) p (runLaw M.toSamplerData n) ≤
          B*sqrt p*(sourcePsi (wordDifferenceRadius M k δ)+sourceRho (resolution n p))*
            ((k:ℝ)+j+1)^2 := by
  let c := localizedSourceConstant M H 1
  let w := fullWordEntropyConstant M m
  have hc : 0 ≤ c := localizedSourceConstant_nonneg M hH _
  have hw : 1 ≤ w := one_le_fullWordEntropyConstant M m
  refine ⟨8*c*w,by positivity,?_⟩
  intro n p hp hle F hF hb k j δ hδ
  let u := resolution n p
  obtain ⟨hu,hu'⟩ := resolution_bounds hp hle
  obtain ⟨Q,hQ,happrox⟩ := wordDifferenceTest_countably_determined M F hF hb k j δ
  let : Countable Q := hQ.to_subtype
  let : Nonempty Q := ⟨(happrox (Classical.arbitrary _)).choose 0⟩
  let G := fun z : WordDifferenceIndex m k j δ => fun x => wordDifferenceTest M F z x/2
  let A := wordDifferenceSourceBrackets M F k j δ hF hb
  have hg (z) : Measurable (G z) := (wordDifferenceTest_properties M hF hb z).1.div_const _
  have hs (z) : lpNorm (G z) 2 M.prior ≤ wordDifferenceRadius M k δ := by
    unfold G
    rw [lpNorm_half]
    linarith only [lpNorm_wordDifferenceTest_le M hF hb hδ z]
  let v := 2*w*((k:ℝ)+j+1)^2
  have hv : 1 ≤ v :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp; positivity))
  have ha (i) : ∃ u : ℕ → Q, ∀ x, Tendsto (fun l => G (u l).val x) atTop (𝓝 (G i x)) := by
    obtain ⟨y,hy⟩ := happrox i
    exact ⟨y, fun x => (hy x).div_const 2⟩
  let X := fun ω => ⨆ z, supError H (interpolatedSource M.toSamplerData n (G z)) ω
  have hm' : Measurable X := measurable_sourceSup_of_pointwise _ n hH hg
    (fun i => (A.bracket 0 (A.select 0 i)).bound_of_contains (A.covers 0 i)) Subtype.val ha
  obtain ⟨hm,hl⟩ := chain_moment A n p u hp hu hu' hH hg hs (min_le_left ..)
    hv (wordDifferenceTemplate_log_card M k j) hm'
  have he : wordDifferenceSource M F k j δ n H = fun ω => 2*X ω := by
    funext ω
    unfold wordDifferenceSource X
    rw [Real.mul_iSup_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply iSup_congr
    intro z
    unfold supError
    rw [Real.mul_iSup_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply iSup_congr
    intro t
    obtain ⟨h,b⟩ := wordDifferenceTest_properties M hF hb z
    rw [source_double _ _ h b, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [he]
  refine ⟨hm.const_mul 2, ?_⟩
  have heq : lpNorm (fun ω => 2*X ω) p (runLaw M.toSamplerData n) =
      2*lpNorm X p (runLaw M.toSamplerData n) := by
    simpa using lpNorm_fun_natCast_mul 2 X p (runLaw M.toSamplerData n)
  rw [heq]
  apply (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans
  have hsv : sqrt v ≤ v := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hx := sourcePsi_nonneg (wordDifferenceRadius_nonneg M k δ)
  calc
    _ ≤ 2*(2*sqrt p*(c*(v*sourcePsi (wordDifferenceRadius M k δ)+v*sourceRho u))) := by
      unfold c; gcongr
    _ = _ := by unfold v u; ring

end ParticleReview.Moderate
