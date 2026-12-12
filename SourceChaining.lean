module

public import WordBracket
public import SourceRemainder
public import SourceChainConstants

/-! # Finite bracket chaining for the physical interpolated source (G3.21–23) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling
variable {d : ℕ} {ι : Type*} {C : ℕ → Type*}

/-- The selected clipped bracket at each scale contains the same physical test pointwise. -/
structure SourceBrackets (M : Model d) (G : ι → Point d → ℝ) (C : ℕ → Type*) where
  bracket : (k : ℕ) → C k → WordBracket d
  select : (k : ℕ) → ι → C k
  covers : ∀ k i, (bracket k (select k i)).Contains (G i)
  width_le : ∀ k j, (bracket k j).width M ≤ 1 / (2:ℝ)^k

namespace SourceBrackets
variable {M : Model d} {G : ι → Point d → ℝ}

/-- An unused pair contributes the zero test. Each active link comes from an actual class member. -/
def link (A : SourceBrackets M G C) (k : ℕ) (j : C (k+1) × C k) : Point d → ℝ := by
  classical
  exact if ∃ i, A.select (k+1) i = j.1 ∧ A.select k i = j.2 then
    (A.bracket (k+1) j.1).lower - (A.bracket k j.2).lower else 0

theorem link_selected (A : SourceBrackets M G C) (k : ℕ) (i : ι) :
    A.link k (A.select (k+1) i, A.select k i) =
      (A.bracket (k+1) (A.select (k+1) i)).lower - (A.bracket k (A.select k i)).lower := by
  simp only [link, ite_eq_left (show ∃ z, A.select (k+1) z = A.select (k+1) i ∧
    A.select k z = A.select k i from ⟨i,rfl,rfl⟩)]

/-- G3.21 in the prior norm, for every member of the entire finite product index. -/
theorem link_properties (A : SourceBrackets M G C) (k : ℕ) (j : C (k+1) × C k) :
    Measurable (A.link k j) ∧ (∀ x, |A.link k j x| ≤ 2) ∧
      lpNorm (A.link k j) 2 M.prior ≤ 3 / (2:ℝ)^(k+1) := by
  classical
  by_cases h : ∃ i, A.select (k+1) i = j.1 ∧ A.select k i = j.2
  · simp only [link,ite_eq_left h]
    obtain ⟨i,hi,hj⟩ := h
    let F := A.bracket (k+1) j.1
    let B := A.bracket k j.2
    have hf : F.Contains (G i) := by simpa only [F,hi] using A.covers (k+1) i
    have hb : B.Contains (G i) := by simpa only [B,hj] using A.covers k i
    refine ⟨F.measurable_lower.sub B.measurable_lower,fun x => (abs_sub _ _).trans
      (by linarith [F.bound_lower x,B.bound_lower x]),?_⟩
    let W (b : WordBracket d) := fun x => b.upper x - b.lower x
    have hm (b : WordBracket d) : MemLp (W b) 2 M.prior := b.memLp_width M
    have he (x) : ‖(F.lower-B.lower) x‖ ≤ (W F + W B) x := by
      change |F.lower x - B.lower x| ≤ F.upper x - F.lower x + (B.upper x - B.lower x)
      have ⟨ha,hc⟩ := hf x
      have ⟨hd,he⟩ := hb x
      apply abs_le.mpr
      constructor <;> linarith
    calc
      _ ≤ lpNorm (W F + W B) 2 M.prior := lpNorm_mono_real ((hm F).add (hm B)) he
      _ ≤ F.width M + B.width M := lpNorm_add_le (hm F) (by norm_num)
      _ ≤ 1/(2:ℝ)^(k+1) + 1/(2:ℝ)^k := add_le_add (A.width_le _ _) (A.width_le _ _)
      _ = _ := by rw [pow_succ]; field_simp; ring
  · simp only [link,ite_eq_right h]
    exact ⟨measurable_zero,fun _ => by norm_num,by simp; positivity⟩

end SourceBrackets

/-- Absolute source evaluations lie below the actual supremum even on the final fractional cell. -/
theorem abs_interpolatedSource_le_supError (D : SamplerData d) (n : ℕ) {H : ℝ}
    (f : Point d → ℝ) (ω : Noise D n) (t : ClockInterval H) :
    |interpolatedSource D n f ω t| ≤ supError H (interpolatedSource D n f) ω := by
  obtain ⟨i,j,a,ha,he⟩ := interpolatedSource_knots D n f H
  let X (j : Fin (⌈population n*H⌉₊+1)) := |sourceNumerator D n f j ω / sqrt (population n)|
  apply le_ciSup (f := fun t : ClockInterval H => |interpolatedSource D n f ω t|) _ t
  refine ⟨Finset.univ.sup' Finset.univ_nonempty X, forall_mem_range.mpr fun s => ?_⟩
  rw [he]
  exact abs_convex_grid_le (ha s) (Finset.le_sup' X (Finset.mem_univ _))
    (Finset.le_sup' X (Finset.mem_univ _))

def sourceTestMaximum {β : Type*} [Fintype β] [Nonempty β] (M : Model d)
    (n : ℕ) (H : ℝ) (f : β → Point d → ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => supError H (interpolatedSource M.toSamplerData n (f i)) ω)

theorem abs_le_sourceTestMaximum {β : Type*} [Fintype β] [Nonempty β]
    (M : Model d) (n : ℕ) {H : ℝ} (f : β → Point d → ℝ) (i : β)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    |interpolatedSource M.toSamplerData n (f i) ω t| ≤ sourceTestMaximum M n H f ω :=
  (abs_interpolatedSource_le_supError _ n (f i) ω t).trans (Finset.le_sup' (fun j => supError H (interpolatedSource M.toSamplerData n (f j)) ω) (Finset.mem_univ i))

private theorem norm_sourceTestMaximum {β : Type*} [Fintype β] [Nonempty β]
    (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) (f : β → Point d → ℝ)
    (hm : ∀ i, Measurable (f i)) {b σ : ℝ} (hb : ∀ i x, |f i x| ≤ b)
    (hσ : ∀ i, lpNorm (f i) 2 M.prior ≤ σ) :
    let h := log (3*(Fintype.card β : ℝ))
    MemLp (sourceTestMaximum M n H f) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (sourceTestMaximum M n H f) 2 (runLaw M.toSamplerData n) ≤
        sourceConcentrationConstant M H * (σ * sqrt (h+1) + b*(h+2)/sqrt (population n)) := by
  apply interpolatedSource_family_max M n hH f hm hb
  intro i
  rw [← lpNorm_two_sq_eq_integral_sq _ (hm i),Real.sqrt_sq lpNorm_nonneg]
  exact hσ i

namespace SourceBrackets
variable {M : Model d} {G : ι → Point d → ℝ}

theorem terminal_prior_mean (A : SourceBrackets M G C) (L : ℕ) (i : C L) :
    (∫ x, (A.bracket L i).upper x - (A.bracket L i).lower x ∂M.prior) ≤ 1/(2:ℝ)^L := by
  let B := A.bracket L i
  let W := fun x => B.upper x - B.lower x
  have hm : Measurable W := B.measurable_upper.sub B.measurable_lower
  have hL : MemLp W 2 M.prior := B.memLp_width M
  have hcov := ProbabilityTheory.variance_nonneg W M.prior
  rw [← ProbabilityTheory.covariance_self hL.aemeasurable,ProbabilityTheory.covariance_eq_sub hL hL] at hcov
  have hi : (∫ x, W x ∂M.prior)^2 ≤ (lpNorm W 2 M.prior)^2 := by
    rw [lpNorm_two_sq_eq_integral_sq _ hm]
    simpa only [sq,Pi.mul_apply] using sub_nonneg.mp hcov
  exact le_trans (le_of_sq_le_sq hi lpNorm_nonneg) (A.width_le L i)

variable [∀ k, Fintype (C k)] [∀ k, Nonempty (C k)]

/-- Finite chaining on the actual row, for every stopping depth L. The terminal
positive residual is kept and controlled instead of taking L to infinity. -/
theorem finite_source_chain [Nonempty ι] (A : SourceBrackets M G C) (n : ℕ)
    {H : ℝ} (hH : 0 ≤ H) (L : ℕ) (hG : ∀ i, Measurable (G i))
    (hSup : Measurable (fun ω => ⨆ i, supError H (interpolatedSource M.toSamplerData n (G i)) ω)) :
    let N := population n
    let κ := sourceConcentrationConstant M H
    let K := historyConcentrationConstant M H
    let BD := 1+(2*H+1)*2^M.T
    let a := 1/(2:ℝ)^L
    let c (j : ℕ) := (Fintype.card (C j) : ℝ)
    let h₀ := log (3*c 0)
    let h (j : ℕ) := log (3*c (j+1)*c j)
    let X := fun ω => ⨆ i, supError H (interpolatedSource M.toSamplerData n (G i)) ω
    MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤
      κ*(sqrt (h₀+1)+(h₀+2)/sqrt N) +
        (∑ j ∈ Finset.range L, κ*((3/(2:ℝ)^(j+1))*sqrt (h j +1) + 2*(h j +2)/sqrt N)) +
        sqrt N*(2*K*BD*a + 2*K*BD/N*(log (c L)+2)+a) := by
  classical
  intro N κ K BD a c h₀ h X
  let μ := runLaw M.toSamplerData n
  let E (j : ℕ) (i : C j) := (A.bracket j i).lower
  let Z := interpolatedSource M.toSamplerData n
  let V := sourceTestMaximum M n H (E 0)
  let U (j : ℕ) := sourceTestMaximum M n H (A.link j)
  let W (i : C L) := fun x => (A.bracket L i).upper x - (A.bracket L i).lower x
  let R := sourceRemainderMaximum M n H W a
  have hWm (i : C L) : Measurable (W i) := (A.bracket L i).measurable_upper.sub (A.bracket L i).measurable_lower
  have hWn (i : C L) : 0 ≤ W i := fun x => sub_nonneg.mpr ((A.bracket L i).ordered x)
  have hWb (i : C L) (x) : W i x ≤ 2 := by
    dsimp [W]
    linarith [(abs_le.mp ((A.bracket L i).bound_upper x)).2,(abs_le.mp ((A.bracket L i).bound_lower x)).1]
  have hWπ (i : C L) : (∫ x, W i x ∂M.prior) ≤ a := A.terminal_prior_mean L i
  have hV := norm_sourceTestMaximum M n hH (E 0) (fun i => (A.bracket 0 i).measurable_lower)
    (fun i => (A.bracket 0 i).bound_lower) (σ := 1) fun i =>
      (lpNorm_mono_real (memLp_const (1:ℝ)) (A.bracket 0 i).bound_lower).trans_eq (by simp)
  have hU (j : ℕ) := norm_sourceTestMaximum M n hH (A.link j) (fun i => (A.link_properties j i).1)
    (fun i => (A.link_properties j i).2.1) (fun i => (A.link_properties j i).2.2)
  have hR := lpNorm_sourceRemainderMaximum_le M n hH W hWm hWn hWb hWπ
  let Y := (V + ∑ j ∈ Finset.range L, U j) + R
  have hSum : MemLp (∑ j ∈ Finset.range L, U j) 2 μ := by
    exact memLp_finsetSum' (Finset.range L) (f := U) fun j _ => (hU j).1
  have hY : MemLp Y 2 μ := (hV.1.add hSum).add hR.1
  have hpath (ω) (i : ι) (t : ClockInterval H) (k : ℕ) :
      |Z (E k (A.select k i)) ω t| ≤ V ω + ∑ j ∈ Finset.range k, U j ω := by
    induction k with
    | zero => simpa [V] using abs_le_sourceTestMaximum M n (E 0) (A.select 0 i) ω t
    | succ k ih =>
      let p := (A.select (k+1) i, A.select k i)
      have hl := abs_le_sourceTestMaximum M n (A.link k) p ω t
      rw [show A.link k p = E (k+1) p.1 - E k p.2 from A.link_selected k i,
        interpolatedSource_sub _ n (A.bracket _ _).measurable_lower (A.bracket _ _).measurable_lower
          (A.bracket _ _).bound_lower (A.bracket _ _).bound_lower] at hl
      change |Z (E (k+1) _) ω t - Z (E k _) ω t| ≤ U k ω at hl
      rw [Finset.sum_range_succ]
      exact (abs_le.mpr ⟨by linarith [(abs_le.mp ih).1,(abs_le.mp hl).1],
        by linarith [(abs_le.mp ih).2,(abs_le.mp hl).2]⟩)
  have hxy (ω) : ‖X ω‖ ≤ Y ω := by
    rw [Real.norm_of_nonneg (show 0 ≤ X ω from Real.iSup_nonneg fun i => Real.iSup_nonneg fun _ => abs_nonneg _)]
    let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
    apply ciSup_le
    intro i
    apply ciSup_le
    intro t
    let j := A.select L i
    have hc := A.covers L i
    have hgr := interpolatedSource_le_remainderMaximum M n hH W hWm hWb hWπ
      ((hG i).sub (A.bracket L j).measurable_lower)
      (g := G i - E L j) (fun x => sub_nonneg.mpr ((hc x).1)) j
      (fun x => sub_le_sub_right (hc x).2 _) ω
    have hdiff := (abs_interpolatedSource_le_supError _ n (G i - E L j) ω t).trans hgr
    rw [interpolatedSource_sub _ n (hG i) (A.bracket L j).measurable_lower
      ((A.bracket L j).bound_of_contains hc) (A.bracket L j).bound_lower] at hdiff
    change |Z (G i) ω t - Z (E L (A.select L i)) ω t| ≤ R ω at hdiff
    simp only [Y,Pi.add_apply,Finset.sum_apply]
    change |Z (G i) ω t| ≤ V ω + (∑ j ∈ Finset.range L, U j ω) + R ω
    have hp := hpath ω i t L
    apply abs_le.mpr
    exact ⟨by linarith [(abs_le.mp hp).1,(abs_le.mp hdiff).1],
      by linarith [(abs_le.mp hp).2,(abs_le.mp hdiff).2]⟩
  refine ⟨hY.mono' hSup.aestronglyMeasurable (ae_of_all _ hxy),(lpNorm_mono_real hY hxy).trans ?_⟩
  calc
    _ ≤ lpNorm V 2 μ + ∑ j ∈ Finset.range L, lpNorm (U j) 2 μ + lpNorm R 2 μ :=
      (lpNorm_add_le (hV.1.add hSum) (by norm_num)).trans (add_le_add_left
        ((lpNorm_add_le hV.1 (by norm_num)).trans (add_le_add_right
          (lpNorm_sum_le (fun j _ => (hU j).1) (by norm_num)) _)) _)
    _ ≤ _ := by
      apply add_le_add _ hR.2
      apply add_le_add
      · simpa only [one_mul] using hV.2
      · apply Finset.sum_le_sum
        intro j _
        simpa only [h,c,Fintype.card_prod,Nat.cast_mul,mul_assoc] using (hU j).2

/-- G3.23, stopped at ceil(log₂ N), for the supremum over the actual class and clock. -/
theorem source_chain_rate [Nonempty ι] (A : SourceBrackets M G C) (n : ℕ) {H : ℝ}
    (hH : 0 ≤ H) (hG : ∀ i, Measurable (G i))
    (hSup : Measurable (fun ω => ⨆ i, supError H (interpolatedSource M.toSamplerData n (G i)) ω))
    {v : ℝ} (hv : 1 ≤ v) (hlog : ∀ j, log (Fintype.card (C j) : ℝ) ≤ v*((j:ℝ)+1)) :
    let N := population n
    let L := Nat.clog 2 (n+2)
    let κ := sourceConcentrationConstant M H
    let K := historyConcentrationConstant M H
    let BD := 1+(2*H+1)*2^M.T
    let X := fun ω => ⨆ i, supError H (interpolatedSource M.toSamplerData n (G i)) ω
    MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤
      20*κ*sqrt v + 5*κ*v*((L:ℝ)+2)^2/sqrt N + v*(1+2*K*BD*((L:ℝ)+4))/sqrt N := by
  obtain ⟨hm,h⟩ := A.finite_source_chain n hH (Nat.clog 2 (n+2)) hG hSup
  exact ⟨hm,h.trans (sourceChainBound_le n (fun j => Fintype.card (C j)) hv
    (sourceConcentrationConstant_nonneg M hH) (exp_nonneg _) (by positivity)
    (fun _ => Fintype.card_pos) hlog)⟩

/-- The universal constant in G3.24 and G3.29, before substituting the
entropy slope of a particular class. -/
theorem source_chain_uniform [Nonempty ι] (A : SourceBrackets M G C) (n : ℕ) {H : ℝ}
    (hH : 0 ≤ H) (hG : ∀ i, Measurable (G i))
    (hSup : Measurable (fun ω => ⨆ i, supError H (interpolatedSource M.toSamplerData n (G i)) ω))
    {v : ℝ} (hv : 1 ≤ v) (hlog : ∀ j, log (Fintype.card (C j) : ℝ) ≤ v*((j:ℝ)+1)) :
    let κ := sourceConcentrationConstant M H
    let K := historyConcentrationConstant M H
    let BD := 1+(2*H+1)*2^M.T
    let X := fun ω => ⨆ i, supError H (interpolatedSource M.toSamplerData n (G i)) ω
    MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤
      v*(400*κ+2+128*K*BD) := by
  obtain ⟨hm,h⟩ := A.finite_source_chain n hH (Nat.clog 2 (n+2)) hG hSup
  exact ⟨hm,h.trans (sourceChainBound_uniform n (fun j => Fintype.card (C j)) hv
    (sourceConcentrationConstant_nonneg M hH) (exp_nonneg _) (by positivity)
    (fun _ => Fintype.card_pos) hlog)⟩

end SourceBrackets
end NestedSampling
