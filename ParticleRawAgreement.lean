module

public import ParticleRawMoments
import all ParticleAdaptiveRawPath

/-! # Agreement in every positive integer moment on the original activation event

On a common noise row compare raw survivor tuning with clipping in a
fixed valid band. The probability of activation needs no quantitative
rate. Hölder uses order 2p for a comparison at order p. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Filter
open scoped Topology
namespace ParticleReview.RawBand
variable {d a : ℕ} {M : Model d} {c C κ H : ℝ} {p : ℕ}

private theorem gap_of_agreement
    {X Y Z : ∀ n, Noise M.toSamplerData n → ℝ}
    (hp : 0 < p) (hm : ∀ n, Measurable (Z n))
    {B : ∀ n, Set (Noise M.toSamplerData n)} (hb : ∀ n, MeasurableSet (B n))
    (ht : Tendsto (fun n => (runLaw M.toSamplerData n).real (B n)) atTop (𝓝 0))
    (he : ∀ n ω, ω ∉ B n → Z n ω = 0)
    (hd : ∀ n ω, ‖Z n ω‖ ≤ ‖X n ω‖ + ‖Y n ω‖)
    {U V : ℝ}
    (hx : ∀ n, MemLp (X n) (↑(2*p:ℕ)) (runLaw M.toSamplerData n) ∧
      lpNorm (X n) (↑(2*p:ℕ)) (runLaw M.toSamplerData n) ≤ U)
    (hy : ∀ n, MemLp (Y n) (↑(2*p:ℕ)) (runLaw M.toSamplerData n) ∧
      lpNorm (Y n) (↑(2*p:ℕ)) (runLaw M.toSamplerData n) ≤ V) :
    (∀ n, MemLp (Z n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (Z n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  let : ENNReal.HolderTriple (↑(2*p:ℕ)) (↑(2*p:ℕ)) (↑p) := by
    constructor
    rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
      ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]
  let q := 2*p
  have hq : 0 < q := by unfold q; positivity
  let μ := runLaw M.toSamplerData
  have hrow (n) : MemLp (Z n) p (μ n) ∧
      lpNorm (Z n) p (μ n) ≤ ((μ n).real (B n)) ^ (1/(q:ℝ)) * (U+V) := by
    let I := (B n).indicator (fun _ => (1:ℝ))
    let W := (fun ω => ‖X n ω‖) + (fun ω => ‖Y n ω‖)
    have hi : MemLp I q (μ n) := (memLp_const _).indicator (hb n).nullMeasurableSet
    have hw : MemLp W q (μ n) := (hx n).1.norm.add (hy n).1.norm
    have hle (ω) : ‖Z n ω‖ ≤ (I • W) ω := by
      by_cases h : ω ∈ B n
      · simpa [I,W,h] using hd n ω
      · simp [I,h,he n ω h]
    have hw' : lpNorm W q (μ n) ≤ U+V := by
      refine (lpNorm_add_le (hx n).1.norm (by exact_mod_cast hq : 1 ≤ (q:ENNReal))).trans ?_
      rw [lpNorm_norm (hx n).1.aestronglyMeasurable,lpNorm_norm (hy n).1.aestronglyMeasurable]
      exact add_le_add (hx n).2 (hy n).2
    have hi' : lpNorm I q (μ n) = ((μ n).real (B n)) ^ (1/(q:ℝ)) := by
      rw [← toReal_eLpNorm]
      unfold I
      rw [eLpNorm_indicator_const (hb n).nullMeasurableSet (by positivity) (by simp)]
      simp [Measure.real,ENNReal.toReal_rpow]
    have hprod : MemLp (I • W) p (μ n) := hi.smul hw
    refine ⟨hprod.mono' (hm n).aestronglyMeasurable (ae_of_all _ hle),
      (lpNorm_mono_real hprod hle).trans ?_⟩
    have hl := eLpNorm_smul_le_mul_eLpNorm (p := ↑q) (q := ↑q) (r := ↑p)
      hi.aestronglyMeasurable hw.aestronglyMeasurable
    rw [← toReal_eLpNorm]
    apply (ENNReal.toReal_mono (ENNReal.mul_ne_top hi.eLpNorm_ne_top hw.eLpNorm_ne_top) hl).trans
    rw [ENNReal.toReal_mul,toReal_eLpNorm,toReal_eLpNorm,← hi']
    exact mul_le_mul_of_nonneg_left hw' lpNorm_nonneg
  have hpos : 0 < 1/(q:ℝ) := by positivity
  have hlim := (ht.rpow_const (p := 1/(q:ℝ)) (Or.inr hpos.le)).mul_const (U+V)
  rw [Real.zero_rpow hpos.ne',zero_mul] at hlim
  exact ⟨fun n => (hrow n).1,squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (hrow n).2) hlim⟩

variable (h : RawBand M κ H c C)
include h

theorem report_gap (hκ : 0 < κ) (hH : 0 ≤ H) (q : AdaptiveReport d H) (hp : 0 < p) :
    let Z := fun n => (rawRule M κ).reportValue q n - (clippedRule M c C κ).reportValue q n
    (∀ n, MemLp (Z n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (Z n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  let A := rawRule M κ
  let S := clippedRule M c C κ
  obtain ⟨_,hx⟩ := (raw_moments M hκ hH).report q (2*p) (by omega)
  obtain ⟨_,hy⟩ := S.reportValue_moments κ h.pos h.lt.le (.inl rfl) q (2*p) (by omega)
  exact gap_of_agreement hp (fun n => (A.measurable_reportValue q n).sub (S.measurable_reportValue q n))
    (measurableSet_clipActivation M c C κ H) (h.activation_tendsto hH)
    (fun _ _ hh => sub_eq_zero.mpr ((h.agreement hh).reportValue q))
    (fun _ _ => norm_sub_le _ _) hx hy

theorem physical_gap (hκ : 0 < κ) (hH : 0 ≤ H) (F : Fin a → PhysicalTest d) (hp : 0 < p) :
    let Z := fun n ω => pathSup H
      ((rawRule M κ).physicalValue F n ω - (clippedRule M c C κ).physicalValue F n ω)
    (∀ n, MemLp (Z n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (Z n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  intro Z
  let A := rawRule M κ
  let S := clippedRule M c C κ
  let X := fun n ω => pathSup H (A.physicalValue F n ω)
  let Y := fun n ω => pathSup H (S.physicalValue F n ω)
  obtain ⟨U,hx⟩ := (raw_moments M hκ hH).physical F (2*p) (by omega)
  obtain ⟨V,hy⟩ := S.physical_pathSup_moment_order κ h.pos h.lt.le (.inl rfl) F hH (2*p) (by omega)
  have hA := A.finiteJumpExpansion_physical F hH
  have hS := S.finiteJumpExpansion_physical F hH
  have hb (n) (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
      ‖A.physicalValue F n ω t - S.physicalValue F n ω t‖ ≤ X n ω + Y n ω :=
    (norm_sub_le _ _).trans (add_le_add (le_ciSup ((hA n).bounded ω) t)
      (le_ciSup ((hS n).bounded ω) t))
  have hm (n) : Measurable (Z n) := by
    let e := fun (ω : Noise M.toSamplerData n) (s : ℝ) =>
      ‖A.physicalValue F n ω (projIcc 0 H hH s) - S.physicalValue F n ω (projIcc 0 H hH s)‖
    have he : Z n = supError H e := by
      funext ω
      apply iSup_congr
      intro t
      simp only [e,A,S,Pi.sub_apply,projIcc_of_mem _ t.2,abs_norm]
    rw [he]
    apply measurable_supError_of_right hH
    · exact fun _ _ => (((hA n).measurable_value _).sub ((hS n).measurable_value _)).norm
    · intro ω _ _
      exact (((hA n).cadlag ω _).1.sub ((hS n).cadlag ω _).1).norm.comp
        continuous_projIcc.continuousWithinAt (fun _ ht => monotone_projIcc hH ht)
    · exact fun ω => ⟨_,fun s _ => (abs_norm _).le.trans (hb n ω (projIcc 0 H hH s))⟩
  refine gap_of_agreement (X := X) (Y := Y) (U := U) (V := V) hp hm
    (measurableSet_clipActivation M c C κ H) (h.activation_tendsto hH) ?_ ?_
    (fun n => ⟨(hx n).1,(hx n).2.1⟩) (fun n => ⟨(hy n).1,(hy n).2.1⟩)
  · intro n ω hh
    have he := (h.agreement hh).physicalValue F
    change (⨆ t : ClockInterval H, ‖(rawRule M κ).physicalValue F n ω t -
      (clippedRule M c C κ).physicalValue F n ω t‖) = 0
    simp [fun t : ClockInterval H => he t t.2]
  · intro n ω
    let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
    rw [Real.norm_of_nonneg (show 0 ≤ Z n ω from Real.iSup_nonneg fun _ => norm_nonneg _)]
    exact (ciSup_le (hb n ω)).trans (add_le_add (le_abs_self _) (le_abs_self _))

theorem polygon_gap (hκ : 0 < κ) (hH : 0 ≤ H) (F : Fin a → PhysicalTest d) (hp : 0 < p) :
    let Z := fun n ω => pathSup H
      ((rawRule M κ).physicalPolygon F H n ω - (clippedRule M c C κ).physicalPolygon F H n ω)
    (∀ n, MemLp (Z n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (Z n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  intro Z
  let A := rawRule M κ
  let S := clippedRule M c C κ
  let X := fun n ω => pathSup H (A.physicalPolygon F H n ω)
  let Y := fun n ω => pathSup H (S.physicalPolygon F H n ω)
  obtain ⟨U,hx⟩ := (raw_moments M hκ hH).physical F (2*p) (by omega)
  obtain ⟨V,hy⟩ := S.physical_pathSup_moment_order κ h.pos h.lt.le (.inl rfl) F hH (2*p) (by omega)
  have he (n) (ω : Noise M.toSamplerData n) : Z n ω =
      ‖A.physicalPolygonPath F H n ω - S.physicalPolygonPath F H n ω‖ :=
    (ContinuousMap.norm_eq_iSup_norm (A.physicalPolygonPath F H n ω - S.physicalPolygonPath F H n ω)).symm
  have hm (n) : Measurable (Z n) := by
    rw [funext (he n)]
    exact ((A.measurable_physicalPolygonPath F H n).sub (S.measurable_physicalPolygonPath F H n)).norm
  refine gap_of_agreement (X := X) (Y := Y) (U := U) (V := V) hp hm
    (measurableSet_clipActivation M c C κ H) (h.activation_tendsto hH) ?_ ?_
    (fun n => (hx n).2.2) (fun n => (hy n).2.2)
  · intro n ω hh
    have hpath : A.physicalPolygonPath F H n ω = S.physicalPolygonPath F H n ω :=
      ContinuousMap.ext (AdaptiveRule.polygon_eq_of_eqOn (by omega : 0 < n+2)
        ((h.agreement hh).physicalValue F))
    rw [he,hpath,sub_self,norm_zero]
  · intro n ω
    rw [he,Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousMap.norm_eq_iSup_norm _).le.trans (le_abs_self _)
    · exact (ContinuousMap.norm_eq_iSup_norm _).le.trans (le_abs_self _)

end ParticleReview.RawBand
