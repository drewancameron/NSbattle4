module

public import WordDifferenceDetermination
public import HigherWordSourceMoments
import Mathlib.Basic.Real.Pointwise

/-! # Source bounds for normalized differences of close mixed words (G4.30) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m k j : ℕ} {δ : ℝ}

theorem WordBracket.half_sub_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |(a-b)/2| ≤ 1 := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_sub a b]

/-- Opposite endpoints bound the half difference. No additional clipping is needed. -/
def WordBracket.halfSub (A B : WordBracket d) : WordBracket d where
  lower x := (A.lower x - B.upper x)/2
  upper x := (A.upper x - B.lower x)/2
  measurable_lower := (A.measurable_lower.sub B.measurable_upper).div_const _
  measurable_upper := (A.measurable_upper.sub B.measurable_lower).div_const _
  bound_lower x := half_sub_bound (A.bound_lower x) (B.bound_upper x)
  bound_upper x := half_sub_bound (A.bound_upper x) (B.bound_lower x)
  ordered x := div_le_div_of_nonneg_right (sub_le_sub (A.ordered x) (B.ordered x)) (by norm_num)

private theorem lpNorm_half {α : Type*} [MeasurableSpace α] (f : α → ℝ) (μ : Measure α) :
    lpNorm (fun x => f x/2) 2 μ = lpNorm f 2 μ / 2 := by
  simpa using lpNorm_fun_div_natCast (by decide : (2:ℕ) ≠ 0) f 2 μ

theorem WordBracket.halfSub_width (M : Model d) (A B : WordBracket d) :
    (A.halfSub B).width M ≤ (A.width M+B.width M)/2 := by
  let f (x) := A.upper x - A.lower x
  let g (x) := B.upper x - B.lower x
  have he : (fun x => (A.halfSub B).upper x - (A.halfSub B).lower x) =
      fun x => (f+g) x/2 := by
    funext x
    simp only [halfSub, Pi.add_apply, f, g]
    ring
  unfold WordBracket.width
  rw [he, lpNorm_half]
  exact div_le_div_of_nonneg_right (lpNorm_add_le (A.memLp_width M) (g := g) (by norm_num))
    (by norm_num)

abbrev WordDifferenceTemplate (M : Model d) (m k j ℓ : ℕ) :=
  FullWordTemplate M m (k+j) (wordDyadicRadius ℓ) × FullWordTemplate M m (k+j) (wordDyadicRadius ℓ)

def wordDifferenceSourceBrackets (M : Model d) (F : Fin m → Point d → ℝ) (k j : ℕ) (δ : ℝ)
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) :
    SourceBrackets M (fun z : WordDifferenceIndex m k j δ => fun x => wordDifferenceTest M F z x/2)
      (WordDifferenceTemplate M m k j) := by
  let A := fullWordSourceBrackets M F (k+j) hF hb
  let l (z : WordDifferenceIndex m k j δ) : WordOrbitIndex m (k+j) :=
    ⟨z.leaf, z.leftWord, by
      simp only [WordDifferenceIndex.leftWord, List.length_append, List.length_map]
      exact (Nat.add_le_add z.hp z.hk).trans_eq (Nat.add_comm ..)⟩
  let r (z : WordDifferenceIndex m k j δ) : WordOrbitIndex m (k+j) :=
    ⟨z.leaf, z.rightWord, by
      simp only [WordDifferenceIndex.rightWord, List.length_append, List.length_map]
      exact (Nat.add_le_add z.hp z.hk).trans_eq (Nat.add_comm ..)⟩
  refine ⟨fun ℓ b => (A.bracket ℓ b.1).halfSub (A.bracket ℓ b.2),
    fun ℓ z => (A.select ℓ (l z), A.select ℓ (r z)), ?_, ?_⟩
  · intro ℓ z x
    obtain ⟨hl,hu⟩ := A.covers ℓ (l z) x
    obtain ⟨hl',hu'⟩ := A.covers ℓ (r z) x
    exact ⟨div_le_div_of_nonneg_right (sub_le_sub hl hu') (by norm_num),
      div_le_div_of_nonneg_right (sub_le_sub hu hl') (by norm_num)⟩
  · intro ℓ b
    exact (WordBracket.halfSub_width M _ _).trans (by
      linarith only [A.width_le ℓ b.1, A.width_le ℓ b.2])

theorem wordDifferenceTemplate_log_card [NeZero m] (M : Model d) (k j ℓ : ℕ) :
    log (Fintype.card (WordDifferenceTemplate M m k j ℓ)) ≤
      2*fullWordEntropyConstant M m*((k:ℝ)+j+1)^2*((ℓ:ℝ)+1) := by
  unfold WordDifferenceTemplate
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  have h := fullWordTemplate_log_card M m (k+j) ℓ (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [Nat.cast_add] at h
  linarith only [h]

def wordDifferenceSource (M : Model d) (F : Fin m → Point d → ℝ)
    (k j : ℕ) (δ : ℝ) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ z : WordDifferenceIndex m k j δ,
    supError H (interpolatedSource M.toSamplerData n (wordDifferenceTest M F z)) ω

theorem source_double (D : SamplerData d) (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 2) (ω : Noise D n) (t : ℝ) :
    interpolatedSource D n f ω t = 2 * interpolatedSource D n (fun x => f x/2) ω t := by
  let g := fun x => f x/2
  have hg : Measurable g := hf.div_const _
  have hg' (x) : |g x| ≤ 1 := by
    unfold g
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [hb x]
  have h := interpolatedSource_sub D n hf hg hb hg' ω t
  rw [show f-g = g by funext x; simp only [Pi.sub_apply,g]; ring] at h
  change _ = 2 * interpolatedSource D n g ω t
  linarith only [h]

private theorem normalized_rate {w c x y a : ℝ}
    (hw : 1 ≤ w) (hc : 0 ≤ c) (hx : 0 ≤ x) (ha : 0 ≤ a) :
    2*(c*(sqrt (2*w*a^2)*x+2*w*a^2*y)) ≤ 4*c*w*(a*x+a^2*y) := by
  have hs : sqrt (2*w*a^2) ≤ 2*w*a := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩) ha
  calc
    _ ≤ 2*(c*(2*w*a*x+2*w*a^2*y)) := by gcongr
    _ = _ := by ring

private theorem source_moment_of_grid [NeZero m] (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (k j n : ℕ) {H : ℝ} (hH : 0 ≤ H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgrid : ∃ Q : Set (WordDifferenceIndex m k j δ), Q.Countable ∧ ∀ i : WordDifferenceIndex m k j δ, ∃ u : ℕ → Q, ∀ x,
      Tendsto (fun l => wordDifferenceTest M F (u l).val x) atTop (𝓝 (wordDifferenceTest M F i x))) :
    MemLp (wordDifferenceSource M F k j δ n H) 2 (runLaw M.toSamplerData n) ∧
    lpNorm (wordDifferenceSource M F k j δ n H) 2 (runLaw M.toSamplerData n) ≤
      4*localizedSourceConstant M H 2*fullWordEntropyConstant M m *
        (((k:ℝ)+j+1)*sourcePsi (wordDifferenceRadius M k δ)+((k:ℝ)+j+1)^2*sourceRho n) := by
  obtain ⟨Q,hQ,happrox⟩ := hgrid
  let : Countable Q := hQ.to_subtype
  let : Nonempty Q := ⟨(happrox (Classical.arbitrary _)).choose 0⟩
  let G := fun z : WordDifferenceIndex m k j δ => fun x => wordDifferenceTest M F z x/2
  let A := wordDifferenceSourceBrackets M F k j δ hF hb
  have hg (z) : Measurable (G z) := (wordDifferenceTest_properties M hF hb z).1.div_const _
  have hs (z) : lpNorm (G z) 2 M.prior ≤ wordDifferenceRadius M k δ := by
    unfold G
    rw [lpNorm_half]
    linarith only [lpNorm_wordDifferenceTest_le M hF hb hδ z]
  have hw := one_le_fullWordEntropyConstant M m
  have hv : 1 ≤ 2*fullWordEntropyConstant M m*((k:ℝ)+j+1)^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp; positivity))
  have hp (i) : ∃ u : ℕ → Q, ∀ x, Tendsto (fun l => G (u l).val x) atTop (𝓝 (G i x)) := by
    obtain ⟨u,hu⟩ := happrox i
    exact ⟨u, fun x => (hu x).div_const 2⟩
  obtain ⟨hm,hl⟩ := A.localized_source_moment n 2 (by norm_num) hH hg hs (min_le_left ..)
    hv (wordDifferenceTemplate_log_card M k j) Subtype.val hp
  let X := fun ω => ⨆ z, supError H (interpolatedSource M.toSamplerData n (G z)) ω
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
  norm_num only [Nat.cast_ofNat] at hm hl
  rw [he]
  refine ⟨hm.const_mul 2, ?_⟩
  have heq : lpNorm (fun ω => 2*X ω) 2 (runLaw M.toSamplerData n) =
      2*lpNorm X 2 (runLaw M.toSamplerData n) := by
    simpa using lpNorm_fun_natCast_mul 2 X 2 (runLaw M.toSamplerData n)
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans
    (normalized_rate hw (localizedSourceConstant_nonneg M hH 2)
      (sourcePsi_nonneg (wordDifferenceRadius_nonneg M k δ)) (by positivity))

/-- G4.30 for the full strict-radius class on the original row. The constant
is uniform in the leaf family, body depth, shared prefix depth, row and radius. -/
theorem wordDifferenceSource_moment [NeZero m] (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (k j n : ℕ) (δ : ℝ), 0 ≤ δ →
      MemLp (wordDifferenceSource M F k j δ n H) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (wordDifferenceSource M F k j δ n H) 2 (runLaw M.toSamplerData n) ≤
        B * (((k:ℝ)+j+1)*sourcePsi (wordDifferenceRadius M k δ)+((k:ℝ)+j+1)^2*sourceRho n) := by
  have hw := one_le_fullWordEntropyConstant M m
  have hc := localizedSourceConstant_nonneg M hH 2
  refine ⟨4*localizedSourceConstant M H 2*fullWordEntropyConstant M m, by positivity, ?_⟩
  intro F hF hb k j n δ hδ
  exact source_moment_of_grid M hF hb k j n hH hδ
    (wordDifferenceTest_countably_determined M F hF hb k j δ)

end NestedSampling
