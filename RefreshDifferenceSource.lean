module

public import RefreshDifferenceDetermination
public import RefreshLocalizedSource
public import RefreshWordBrackets
import RefreshApplications
import all WordDifferenceSource

/-! # G4.30 for differences of scheduled mixed words

Half differences have envelope one. Pairing the opposite endpoints of
two clipped brackets preserves the dyadic radius. The source is doubled
only after applying G4.16 on that normalized class. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)

private def wordDifferenceSourceBrackets (hrev : S.Reversible) (F : Fin m → Point d → ℝ) (k j : ℕ) (δ : ℝ)
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) :
    SourceBrackets M (fun z : WordDifferenceIndex m k j δ => fun x => S.wordDifferenceTest F z x/2)
      (WordDifferenceTemplate M m k j) := by
  let A := S.fullWordSourceBrackets_of_reversible hrev F (k+j) hF hb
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

def wordDifferenceSource (F : Fin m → Point d → ℝ)
    (k j : ℕ) (δ : ℝ) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ z : WordDifferenceIndex m k j δ,
    supError H (S.interpolatedSource n (S.wordDifferenceTest F z)) ω

theorem source_double (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 2) (ω : Noise M.toSamplerData n) (t : ℝ) :
    S.interpolatedSource n f ω t = 2 * S.interpolatedSource n (fun x => f x/2) ω t := by
  let g := fun x => f x/2
  have hg : Measurable g := hf.div_const _
  have hg' (x) : |g x| ≤ 1 := by
    unfold g
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [hb x]
  have h := S.interpolatedSource_sub n hf hg hb hg' ω t
  rw [show f-g = g by funext x; simp only [Pi.sub_apply,g]; ring] at h
  change _ = 2 * S.interpolatedSource n g ω t
  linarith only [h]

private theorem source_moment_of_grid [NeZero m] (hrev : S.Reversible) (p : ℕ) (hp : 0 < p)
    {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (k j n : ℕ) {H : ℝ} (hH : 0 ≤ H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgrid : ∃ Q : Set (WordDifferenceIndex m k j δ), Q.Countable ∧ ∀ i : WordDifferenceIndex m k j δ, ∃ u : ℕ → Q, ∀ x,
      Tendsto (fun l => S.wordDifferenceTest F (u l).val x) atTop (𝓝 (S.wordDifferenceTest F i x))) :
    MemLp (S.wordDifferenceSource F k j δ n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (S.wordDifferenceSource F k j δ n H) p (runLaw M.toSamplerData n) ≤
      4*localizedSourceConstant M H p*fullWordEntropyConstant M m *
        (((k:ℝ)+j+1)*sourcePsi (wordDifferenceRadius M k δ)+((k:ℝ)+j+1)^2*sourceRho n) := by
  obtain ⟨Q,hQ,happrox⟩ := hgrid
  let : Countable Q := hQ.to_subtype
  let : Nonempty Q := ⟨(happrox (Classical.arbitrary _)).choose 0⟩
  let G := fun z : WordDifferenceIndex m k j δ => fun x => S.wordDifferenceTest F z x/2
  let A := S.wordDifferenceSourceBrackets hrev F k j δ hF hb
  have hg (z) : Measurable (G z) := (S.wordDifferenceTest_properties hF hb z).1.div_const _
  have hs (z) : lpNorm (G z) 2 M.prior ≤ wordDifferenceRadius M k δ := by
    unfold G
    rw [lpNorm_half]
    linarith only [S.lpNorm_wordDifferenceTest_le hrev hF hb hδ z]
  have hw := one_le_fullWordEntropyConstant M m
  have hv : 1 ≤ 2*fullWordEntropyConstant M m*((k:ℝ)+j+1)^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp; positivity))
  have hpoint (i) : ∃ u : ℕ → Q, ∀ x, Tendsto (fun l => G (u l).val x) atTop (𝓝 (G i x)) := by
    obtain ⟨u,hu⟩ := happrox i
    exact ⟨u, fun x => (hu x).div_const 2⟩
  obtain ⟨hm,hl⟩ := S.localized_source_moment (S.invariant_moves hrev) A n p hp hH hg hs (min_le_left ..)
    hv (wordDifferenceTemplate_log_card M k j) Subtype.val hpoint
  let X := fun ω => ⨆ z, supError H (S.interpolatedSource n (G z)) ω
  have he : S.wordDifferenceSource F k j δ n H = fun ω => 2*X ω := by
    funext ω
    unfold wordDifferenceSource X
    rw [Real.mul_iSup_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply iSup_congr
    intro z
    unfold supError
    rw [Real.mul_iSup_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply iSup_congr
    intro t
    obtain ⟨h,b⟩ := S.wordDifferenceTest_properties hF hb z
    rw [S.source_double _ h b, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [he]
  refine ⟨hm.const_mul 2, ?_⟩
  have heq : lpNorm (fun ω => 2*X ω) p (runLaw M.toSamplerData n) =
      2*lpNorm X p (runLaw M.toSamplerData n) := by
    simpa using lpNorm_fun_natCast_mul 2 X p (runLaw M.toSamplerData n)
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans
    (normalized_rate hw (localizedSourceConstant_nonneg M hH p)
      (sourcePsi_nonneg (wordDifferenceRadius_nonneg M k δ)) (by positivity))

/-- G4.30 for the full strict-radius class on the scheduled row at all positive integer orders. The constant
is uniform in the leaf family, body depth, shared prefix depth, row and radius. -/
theorem wordDifferenceSource_moment_order [NeZero m] (hrev : S.Reversible) (p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (k j n : ℕ) (δ : ℝ), 0 ≤ δ →
      MemLp (S.wordDifferenceSource F k j δ n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.wordDifferenceSource F k j δ n H) p (runLaw M.toSamplerData n) ≤
        B * (((k:ℝ)+j+1)*sourcePsi (wordDifferenceRadius M k δ)+((k:ℝ)+j+1)^2*sourceRho n) := by
  have hw := one_le_fullWordEntropyConstant M m
  have hc := localizedSourceConstant_nonneg M hH p
  refine ⟨4*localizedSourceConstant M H p*fullWordEntropyConstant M m, by positivity, ?_⟩
  intro F hF hb k j n δ hδ
  exact S.source_moment_of_grid hrev p hp hF hb k j n hH hδ
    (S.wordDifferenceTest_countably_determined F hF hb k j δ)

/-- The second moment entering the centered word recursion. -/
theorem wordDifferenceSource_moment [NeZero m] (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (k j n : ℕ) (δ : ℝ), 0 ≤ δ →
      MemLp (S.wordDifferenceSource F k j δ n H) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (S.wordDifferenceSource F k j δ n H) 2 (runLaw M.toSamplerData n) ≤
        B * (((k:ℝ)+j+1)*sourcePsi (wordDifferenceRadius M k δ)+((k:ℝ)+j+1)^2*sourceRho n) := by
  simpa using S.wordDifferenceSource_moment_order (m := m) hrev 2 (by decide) hH

end NestedSampling.RefreshSchedule
