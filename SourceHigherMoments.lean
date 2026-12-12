module

public import SourceFamilyMaximum
public import HistoricalHigherMoments

/-! # Higher moments of finite physical source maxima (G4.15) -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace NestedSampling
variable {d : ℕ}

/-- At the moment scale h+p, the tangent to the square root dominates the
Bernstein threshold everywhere and is exact at u=p. Thus only one affine
exponential excess is needed for both terms. -/
theorem bernstein_tangent_majorant {a b h p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 ≤ h) (hp : 0 < p) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A+B*p = a*Real.sqrt (h+p)+b*(h+p) ∧
      ∀ u, 0 ≤ u → a*Real.sqrt (h+u)+b*(h+u) ≤ A+B*u := by
  let s := Real.sqrt (h+p)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have he : s^2 = h+p := Real.sq_sqrt (by linarith)
  let c := a/(2*s)
  have hc : 0 ≤ c := div_nonneg ha (by positivity)
  have hcs : c*(2*s) = a := div_mul_cancel₀ _ (by positivity)
  refine ⟨c*(2*h+p)+b*h,c+b,by positivity,by positivity,?_,?_⟩
  · change c*(2*h+p)+b*h+(c+b)*p = a*s+b*(h+p)
    nlinarith only [congrArg (fun x : ℝ => 2*c*x) he,congrArg (fun x : ℝ => x*s) hcs]
  · intro u hu
    have he' := Real.sq_sqrt (show 0 ≤ h+u by positivity)
    have hroot : 2*s*Real.sqrt (h+u) ≤ 2*h+p+u := by
      nlinarith only [he,he',sq_nonneg (s-Real.sqrt (h+u))]
    calc
      _ = c*(2*s*Real.sqrt (h+u)) + b*(h+u) := by rw [← mul_assoc,hcs]
      _ ≤ c*(2*h+p+u)+b*(h+u) := by gcongr
      _ = _ := by ring

/-- A union bound and the common tangent give an affine tail for the finite
maximum. The logarithmic multiplicity includes G3.13's factor three. -/
theorem bernstein_family_affine_tail {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι] (X : ι → Ω → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : ∀ i x, 0 ≤ x →
      μ.real {ω | a*sqrt x+b*x < X i ω} ≤ exp (-x)*3) {p : ℝ} (hp : 0 < p) :
    let h := log (3*(Fintype.card ι:ℝ))
    let Y (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A+B*p = a*sqrt (h+p)+b*(h+p) ∧
      ∀ u, 0 < u → μ.real {ω | A+B*u < Y ω} ≤ exp (-u) := by
  classical
  intro h Y
  have hcard : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hh : 0 ≤ h := log_nonneg (by linarith)
  obtain ⟨A,B,hA,hB,he,hmajor⟩ := bernstein_tangent_majorant ha hb hh hp
  refine ⟨A,B,hA,hB,he,?_⟩
  intro u hu
  let E (i : ι) := {ω | a*sqrt (h+u)+b*(h+u) < X i ω}
  have hsub : {ω | A+B*u < Y ω} ⊆ ⋃ i, E i := by
    intro ω hω
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => X i ω)
    refine mem_iUnion.mpr ⟨i,?_⟩
    change a*sqrt (h+u)+b*(h+u) < X i ω
    rw [← hi]
    exact (hmajor u hu.le).trans_lt hω
  calc
    _ ≤ μ.real (⋃ i, E i) := measureReal_mono hsub
    _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, exp (-(h+u))*3 := Finset.sum_le_sum fun i _ => ht i _ (by linarith)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [show -(h+u) = -u-h by ring,exp_sub,exp_log (by linarith : 0 < 3*(Fintype.card ι:ℝ))]
      field_simp


/-- G4.15 for the actual initial-plus-birth polygon under the sampler row law.
The argument applies to every positive integer order, including all positive
even orders used for the residual estimates. -/
theorem interpolatedSource_family_max_lp (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    {B σ : ℝ} (hb : ∀ i z, |f i z| ≤ B) (hσ : ∀ i, lpNorm (f i) 2 M.prior ≤ σ)
    (p : ℕ) (hp : 0 < p) :
    let h := log (3*(Fintype.card ι : ℝ))
    let X (ω : Noise M.toSamplerData n) := Finset.univ.sup' Finset.univ_nonempty
      (fun i => supError H (interpolatedSource M.toSamplerData n (f i)) ω)
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      sourceConcentrationConstant M H * (σ * sqrt (h+p) + B*(h+p)/sqrt (population n)) := by
  classical
  intro h X
  let κ := sourceConcentrationConstant M H
  let S i := supError H (interpolatedSource M.toSamplerData n (f i))
  let μ := runLaw M.toSamplerData n
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb (Classical.arbitrary ι) 0)
  have hσ₀ : 0 ≤ σ := lpNorm_nonneg.trans (hσ (Classical.arbitrary ι))
  have hκ : 0 ≤ κ := sourceConcentrationConstant_nonneg M hH
  have hm (i) : Measurable (S i) := measurable_interpolatedSource_sup _ n hH (hf i) (hb i)
  have hXm : Measurable X := by
    convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hm i) using 1
    ext ω
    exact (Finset.sup'_apply Finset.univ_nonempty S ω).symm
  have hXn (ω) : 0 ≤ X ω := Finset.le_sup'_of_le _ (Finset.mem_univ (Classical.arbitrary ι))
    (Real.iSup_nonneg fun _ => abs_nonneg _)
  have ht (i) (x : ℝ) (hx : 0 ≤ x) :
      μ.real {ω | κ*σ*sqrt x+(κ*B/sqrt (population n))*x < S i ω} ≤ exp (-x)*3 := by
    apply (measureReal_mono (μ := μ) ?_).trans (interpolatedSource_tail M n hH (hf i) (hb i) hx)
    intro ω hω
    change κ*(sqrt (∫ z, (f i z)^2 ∂M.prior) * sqrt x + B*x/sqrt (population n)) < S i ω
    rw [← lpNorm_two_sq_eq_integral_sq _ (hf i),Real.sqrt_sq lpNorm_nonneg]
    refine lt_of_le_of_lt ?_ hω
    calc
      _ ≤ κ*(σ*sqrt x+B*x/sqrt (population n)) := by gcongr; exact hσ i
      _ = _ := by ring
  obtain ⟨A,E,hA,hE,he,htail⟩ := bernstein_family_affine_tail S (mul_nonneg hκ hσ₀)
    (div_nonneg (mul_nonneg hκ hB) (sqrt_nonneg _)) ht (show 0 < (p:ℝ) by exact_mod_cast hp)
  obtain ⟨hL,hLp⟩ := lpNorm_le_add_mul_nat_of_exp_tail p hp hXm hXn hA hE htail
  refine ⟨hL,hLp.trans (he.trans ?_).le⟩
  change κ*σ*sqrt (h+p)+(κ*B/sqrt (population n))*(h+p) = _
  ring

end NestedSampling
