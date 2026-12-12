module

public import SourceChaining
public import WordBracketEntropy
public import WordOrbit

/-! # Chaining on the actual mixed-word and inflow-word source orbits (G3.24, G3.29) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace NestedSampling
variable {d m : ℕ}

def fullWordSourceBrackets (M : Model d) (F : Fin m → Point d → ℝ) (k : ℕ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) :
    SourceBrackets M (wordOrbitTest M F (k := k)) (fun ℓ => FullWordTemplate M m k (wordDyadicRadius ℓ)) where
  bracket _ := fullWordTemplateBracket M F hf hb
  select ℓ z := (fullWordTemplateBracket_covers M F hf hb z.1 z.2.val z.2.property (wordDyadicRadius ℓ)).choose
  covers ℓ z := (fullWordTemplateBracket_covers M F hf hb z.1 z.2.val z.2.property (wordDyadicRadius ℓ)).choose_spec
  width_le ℓ s := fullWordTemplateBracket_width M F hf hb s (wordDyadicRadius_pos ℓ)

/-- Leaf indices and all sequences of inflow parameters of length at most k. -/
abbrev InflowOrbitIndex (m k : ℕ) (α : Type*) := Fin m × {a : List α // a.length ≤ k}

instance (m k : ℕ) (α : Type*) [NeZero m] : Nonempty (InflowOrbitIndex m k α) :=
  ⟨0, [], Nat.zero_le k⟩

def inflowOrbitToWord {α : Type*} (v : α → Icc (0:ℝ) 1) {k : ℕ} (i : InflowOrbitIndex m k α) :
    WordOrbitIndex m k :=
  ⟨i.1, i.2.val.map (fun x => WordOp.inflow (v x)), by simpa using i.2.property⟩

def inflowWordOrbitSource (M : Model d) (F : Fin m → Point d → ℝ) (k n : ℕ) (H : ℝ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ z : InflowOrbitIndex m k (Icc (0:ℝ) 1),
    supError H (interpolatedSource M.toSamplerData n (wordOrbitTest M F (inflowOrbitToWord id z))) ω

/-- Keeping only inflow tags saves one binary choice at every node. -/
def inflowWordSourceBrackets (M : Model d) (F : Fin m → Point d → ℝ) (k : ℕ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) :
    SourceBrackets M (fun z : InflowOrbitIndex m k (Icc (0:ℝ) 1) =>
      wordOrbitTest M F (inflowOrbitToWord id z)) (fun ℓ => InflowWordTemplate M m k (wordDyadicRadius ℓ)) where
  bracket _ := inflowWordTemplateBracket M F hf hb
  select ℓ z := (inflowWordTemplateBracket_covers M F hf hb z.1 z.2.val z.2.property (wordDyadicRadius ℓ)).choose
  covers ℓ z := (inflowWordTemplateBracket_covers M F hf hb z.1 z.2.val z.2.property (wordDyadicRadius ℓ)).choose_spec
  width_le ℓ s := inflowWordTemplateBracket_width M F hf hb s (wordDyadicRadius_pos ℓ)

def rationalInflowApprox {k : ℕ} (i : InflowOrbitIndex m k (Icc (0:ℝ) 1)) (j : ℕ) :
    InflowOrbitIndex m k (Icc (0:ℚ) 1) :=
  ⟨i.1,i.2.val.map (fun a => rationalWordMass a j), by simpa using i.2.property⟩

theorem rationalInflowApprox_word {k : ℕ} (i : InflowOrbitIndex m k (Icc (0:ℝ) 1)) (j : ℕ) :
    inflowOrbitToWord castWordMass (rationalInflowApprox i j) = (((inflowOrbitToWord id i).approx j).toReal) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  simp [inflowOrbitToWord,rationalInflowApprox,RationalWordOrbitIndex.toReal,WordOrbitIndex.approx,
    rationalWordApprox,encodeWord,decodeWordOp,RationalWordOp.toWordOp,List.map_map,Function.comp_def]

theorem inflowWordOrbitSource_eq_rational [NeZero m] (M : Model d) {F : Fin m → Point d → ℝ}
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k n : ℕ)
    (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H) :
    inflowWordOrbitSource M F k n H ω = ⨆ q : InflowOrbitIndex m k (Icc (0:ℚ) 1),
      supError H (interpolatedSource M.toSamplerData n (wordOrbitTest M F (inflowOrbitToWord castWordMass q))) ω := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let E (z : WordOrbitIndex m k) := supError H (interpolatedSource M.toSamplerData n (wordOrbitTest M F z)) ω
  have hE (z : WordOrbitIndex m k) : E z ≤ wordOrbitSource M F k n H ω := le_wordOrbitSource M hf hb ω hH z
  have hQ : BddAbove (range fun q : InflowOrbitIndex m k (Icc (0:ℚ) 1) => E (inflowOrbitToWord castWordMass q)) :=
    ⟨_,forall_mem_range.mpr fun q => hE _⟩
  have hR : BddAbove (range fun i : InflowOrbitIndex m k (Icc (0:ℝ) 1) => E (inflowOrbitToWord id i)) :=
    ⟨_,forall_mem_range.mpr fun i => hE _⟩
  change (⨆ i, E (inflowOrbitToWord id i)) = ⨆ q, E (inflowOrbitToWord castWordMass q)
  apply le_antisymm
  · apply ciSup_le
    intro i
    apply ciSup_le
    intro t
    apply le_of_tendsto (tendsto_interpolatedSource_wordOrbitApprox M hf hb (inflowOrbitToWord id i) ω t).abs
    refine Eventually.of_forall fun j => (le_source_sup_unit _ n ω t.2
      (wordOrbitTest_properties M hf hb _).2).trans ?_
    change E (((inflowOrbitToWord id i).approx j).toReal) ≤ _
    rw [← rationalInflowApprox_word]
    exact le_ciSup (f := fun q => E (inflowOrbitToWord castWordMass q)) hQ _
  · apply ciSup_le
    intro q
    let i : InflowOrbitIndex m k (Icc (0:ℝ) 1) :=
      ⟨q.1,q.2.val.map castWordMass,by simpa using q.2.property⟩
    have he : inflowOrbitToWord castWordMass q = inflowOrbitToWord id i := by
      refine Prod.ext ?_ ?_
      · rfl
      apply Subtype.ext
      simp [i,inflowOrbitToWord,List.map_map,Function.comp_def]
    rw [he]
    exact le_ciSup (f := fun i => E (inflowOrbitToWord id i)) hR _

theorem measurable_inflowWordOrbitSource [NeZero m] (M : Model d) {F : Fin m → Point d → ℝ}
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k n : ℕ)
    {H : ℝ} (hH : 0 ≤ H) : Measurable (inflowWordOrbitSource M F k n H) := by
  change Measurable fun ω => inflowWordOrbitSource M F k n H ω
  simp_rw [inflowWordOrbitSource_eq_rational M hf hb k n _ hH]
  apply Measurable.iSup
  intro q
  exact measurable_interpolatedSource_sup _ n hH (wordOrbitTest_properties M hf hb _).1
    (wordOrbitTest_properties M hf hb _).2

/-- The common G3.24 source constant, independent of leaves, depth, and row. -/
def wordSourceChainConstant (M : Model d) (H : ℝ) : ℝ :=
  400*sourceConcentrationConstant M H+2+
    128*historyConcentrationConstant M H*(1+(2*H+1)*2^M.T)

theorem wordSourceChainConstant_nonneg (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    0 ≤ wordSourceChainConstant M H := by
  have hκ := sourceConcentrationConstant_nonneg M hH
  have hK : 0 ≤ historyConcentrationConstant M H := Real.exp_nonneg _
  unfold wordSourceChainConstant
  positivity

theorem one_le_fullWordEntropyConstant (M : Model d) (m : ℕ) [NeZero m] :
    1 ≤ fullWordEntropyConstant M m := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hd : 1 ≤ 1+4*(wordBracketKappa M)^2 := by nlinarith [sq_nonneg (wordBracketKappa M)]
  unfold fullWordEntropyConstant
  linarith [Real.log_nonneg hm,Real.log_nonneg hd]

theorem one_le_inflowEntropyConstant (M : Model d) : 1 ≤ inflowEntropyConstant M := by
  have hd : 1 ≤ 1+(inflowBracketScale M)^2 := by nlinarith [sq_nonneg (inflowBracketScale M)]
  unfold inflowEntropyConstant
  linarith [Real.log_nonneg hd,Real.log_nonneg (one_lt_inflowBracketBase M).le,
    Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

/-- G3.29, under each physical row law, for all real C/H words on the given leaves. -/
theorem wordOrbitSource_uniform [NeZero m] (M : Model d) {F : Fin m → Point d → ℝ}
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k n : ℕ)
    {H : ℝ} (hH : 0 ≤ H) :
    MemLp (wordOrbitSource M F k n H) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (wordOrbitSource M F k n H) 2 (runLaw M.toSamplerData n) ≤
        fullWordEntropyConstant M m * wordSourceChainConstant M H * ((k:ℝ)+1)^2 := by
  have hv : 1 ≤ fullWordEntropyConstant M m * ((k:ℝ)+1)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_fullWordEntropyConstant M m) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  obtain ⟨hm,h⟩ := (fullWordSourceBrackets M F k hf hb).source_chain_uniform n hH
    (fun z => (wordOrbitTest_properties M hf hb z).1) (measurable_wordOrbitSource M hf hb k n hH) hv
    (fun ℓ => fullWordTemplate_log_card M m k ℓ (Nat.pos_of_ne_zero (NeZero.ne m)))
  exact ⟨hm,h.trans_eq (by unfold wordSourceChainConstant; ring)⟩

/-- G3.24 with the H-only entropy coefficient and two normalized Borel leaves. -/
theorem inflowWordOrbitSource_uniform (M : Model d) {F : Fin 2 → Point d → ℝ}
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k n : ℕ)
    {H : ℝ} (hH : 0 ≤ H) :
    MemLp (inflowWordOrbitSource M F k n H) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (inflowWordOrbitSource M F k n H) 2 (runLaw M.toSamplerData n) ≤
        inflowEntropyConstant M * wordSourceChainConstant M H * ((k:ℝ)+1)^2 := by
  have hv : 1 ≤ inflowEntropyConstant M * ((k:ℝ)+1)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_inflowEntropyConstant M) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  obtain ⟨hm,h⟩ := (inflowWordSourceBrackets M F k hf hb).source_chain_uniform n hH
    (fun z => (wordOrbitTest_properties M hf hb _).1) (measurable_inflowWordOrbitSource M hf hb k n hH) hv
    (inflowWordTemplate_log_card M k)
  exact ⟨hm,h.trans_eq (by unfold wordSourceChainConstant; ring)⟩

end NestedSampling
