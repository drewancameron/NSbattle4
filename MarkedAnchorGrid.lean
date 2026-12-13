module

public import MarkedAnchorFit
public import MarkedAnchorTimeMesh
public import EvidenceGridResidual
public import EvidenceGridCutStrip

/-! # Signed grid errors for a common cloud of recorded anchors -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology
namespace NestedSampling
variable {d n k : ℕ} {φ : Point d → ℝ} {R : ℝ}

/-- The fitted mark change, including the mass factor and strict cut. -/
def markedGridForcing (M : Model d) (φ : Point d → ℝ) (X : Label n → Point d) (j : ℕ) (x : Point d) : ℝ :=
  let a := r ((j:ℝ)/population n)
  if recordedPotentialCut (M.V ∘ X) a (M.V x) then
    a * (empiricalReplacementTest M X a φ x - φ x)
  else 0

/-- The grid evaluates the continuation at the next index and the cut at j. -/
def markedGridUpdate (M : Model d) (φ : Point d → ℝ) (X : Label n → Point d)
    (W : ℕ → Point d → ℝ) (j : ℕ) (x : Point d) : ℝ :=
  markedGridForcing M φ X j x + empiricalGridAction M X j (W (j+1)) x

/-- Signed cumulative residual, retaining the target's terminal value. -/
def markedGridDefect (M : Model d) (φ : Point d → ℝ) (X : Label n → Point d) (k : ℕ)
    (W : ℕ → Point d → ℝ) (j : ℕ) (x : Point d) : ℝ :=
  (1 / population n) * (∑ l ∈ Finset.Ico j k, markedGridUpdate M φ X W l x) - W j x

theorem markedGridUpdate_sub (M : Model d) (φ : Point d → ℝ) (X : Label n → Point d)
    (V W : ℕ → Point d → ℝ) (j : ℕ) (x : Point d) :
    markedGridUpdate M φ X V j x - markedGridUpdate M φ X W j x =
      empiricalGridAction M X j (fun y => V (j+1) y - W (j+1) y) x := by
  simp only [markedGridUpdate, add_sub_add_left_eq_sub, empiricalGridAction]
  split <;> simp [empiricalReplacementTest_sub]

/-- Exact telescoping up to the last complete cell, including an empty interval. -/
theorem markedGridCorrection_eq_sum (M : Model d) (φ : Point d → ℝ) (X : Label n → Point d)
    {j : ℕ} (hj : j ≤ k) (x : Point d) :
    markedGridCorrection M φ X (k-j) j x = (1/population n) *
      ∑ l ∈ Finset.Ico j k, markedGridUpdate M φ X
        (fun i => markedGridCorrection M φ X (k-i) i) l x := by
  induction hj using Nat.decreasingInduction with
  | self => simp [markedGridCorrection]
  | of_succ j hj ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot hj, mul_add, ← ih]
    rw [markedGridCorrection_step M φ X hj x]
    simp only [markedGridUpdate, markedGridForcing, empiricalGridAction]
    split <;> ring

/-- A single envelope for the signed cumulative defects suffices. Both the
target and the set of points may depend on the same original cloud. -/
theorem markedGridCorrection_sub_le_of_defect (M : Model d) (φ : Point d → ℝ) (X : Label n → Point d)
    {S : Set (Point d)} (hX : ∀ i, X i ∈ S) {W : ℕ → Point d → ℝ} {D : ℝ}
    (hb : ∀ j ≤ k, ∀ x ∈ S, |markedGridDefect M φ X k W j x| ≤ D) :
    ∀ j ≤ k, ∀ x ∈ S, |markedGridCorrection M φ X (k-j) j x - W j x| ≤
      D * Real.exp ((k:ℝ)/population n) := by
  let V := fun j => markedGridCorrection M φ X (k-j) j
  let E := fun j x => V j x - W j x
  have heq (j) (hj : j ≤ k) (x) (_hx : x ∈ S) :
      E j x = markedGridDefect M φ X k W j x + (1/population n) *
        ∑ l ∈ Finset.Ico j k, empiricalGridAction M X l (E (l+1)) x := by
    have hv : V j x = (1/population n) *
        ∑ l ∈ Finset.Ico j k, markedGridUpdate M φ X V l x :=
      markedGridCorrection_eq_sum M φ X hj x
    have he (l) : empiricalGridAction M X l (E (l+1)) x =
        markedGridUpdate M φ X V l x - markedGridUpdate M φ X W l x :=
      (markedGridUpdate_sub M φ X V W l x).symm
    change V j x - W j x = _
    simp only [hv, markedGridDefect, he, Finset.sum_sub_distrib]
    ring
  intro j hj x hx
  have hD := (abs_nonneg _).trans (hb j hj x hx)
  have hN : 0 < population n := by unfold population; positivity
  refine (empiricalGridGronwall M X hX heq hb j hj x hx).trans ?_
  apply mul_le_mul_of_nonneg_left _ hD
  calc
    _ ≤ Real.exp (1 / population n) ^ (k-j) := pow_le_pow_left₀ (by positivity)
      (by simpa only [add_comm] using Real.add_one_le_exp (1 / population n)) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, mul_one_div]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.sub_le k j) hN.le)

private theorem mask_error (P Q S : Prop) [Decidable P] [Decidable Q] [Decidable S]
    {U V D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hU : |U| ≤ B)
    (hUV : Q → |U-V| ≤ D) (hS : ¬(P ↔ Q) → S) :
    |(if P then U else 0) - (if Q then V else 0)| ≤ D + (if S then B else 0) := by
  have hpos : 0 ≤ if S then B else 0 := by split <;> positivity
  by_cases hp : P <;> by_cases hq : Q
  · simpa [hp,hq] using (hUV hq).trans (le_add_of_nonneg_right hpos)
  · have hs := hS fun h => hq (h.mp hp)
    simp only [hp,hq,hs,ite_true,ite_false,sub_zero]
    linarith
  · have hs := hS fun h => hp (h.mpr hq)
    simp only [hp,hq,hs,ite_true,ite_false,zero_sub,abs_neg]
    have hv := abs_sub_le V U 0
    rw [sub_zero,sub_zero,abs_sub_comm V U] at hv
    linarith [hUV hq]
  · simp [hp,hq,add_nonneg hD hpos]

/-- Two deterministic terminal tests are compared with the empirical kernel
only when the true seed cut holds. A disagreement of the two seed cuts is
charged to the time strip for this same position. -/
theorem markedGridUpdate_error_le (M : Model d) (hlik : ∀ y, |φ y| ≤ R) (X : Label n → Point d)
    {η s H A eL eF : ℝ} (hs : 0 ≤ s) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (heL : 0 ≤ eL) (heF : 0 ≤ eF) (x : Point d)
    (hfit : ∀ a ∈ Icc (0:ℝ) 1, |fittedMass M X a-a| ≤ η)
    (W : ℕ → Point d → ℝ) (F : Point d → ℝ)
    (hW : ∀ y, |W (completed n s+1) y| ≤ H)
    (hWF : ∀ y, |W (completed n s+1) y - F y| ≤ A)
    (hL : M.mass x < r s → |empiricalReplacementTest M X (r ((completed n s:ℝ)/population n)) φ x -
      replacementTest M (r s) φ x| ≤ eL)
    (hF : M.mass x < r s → |empiricalReplacementTest M X (r ((completed n s:ℝ)/population n)) F x -
      replacementTest M (r s) F x| ≤ eF) :
    |markedGridUpdate M φ X W (completed n s) x -
      (r s * markedForcing M φ s x + positiveGenerator M s F x)| ≤
        ((2*R)/population n+A+eL+eF) +
          (if |r s-M.mass x| ≤ η+1/population n then 2*R+H else 0) := by
  let j := completed n s
  let a := r ((j:ℝ)/population n)
  let P := empiricalReplacementTest M X a
  let Q := replacementTest M (r s)
  let U := a*(P φ x - φ x) + P (W (j+1)) x
  let V := r s*(Q φ x - φ x) + Q F x
  have hn : 0 < population n := by unfold population; positivity
  have ha : |a| ≤ 1 := by
    unfold a r; rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) hn.le))
  have hr : |r s| ≤ 1 := by
    rw [r,abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hR := (abs_nonneg _).trans (hlik x)
  have hp : |P φ x-φ x| ≤ 2*R :=
    (abs_sub ..).trans ((add_le_add (abs_empiricalReplacementTest_le M X a hlik x) (hlik x)).trans_eq (by ring))
  have hu : |U| ≤ 2*R+H := (abs_add_le ..).trans (add_le_add
    ((abs_mul ..).le.trans ((mul_le_mul ha hp (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
    (abs_empiricalReplacementTest_le M X a hW x))
  have hdiff (hq : M.mass x < r s) : |U-V| ≤ (2*R)/population n+A+eL+eF := by
    have h1 : |(a-r s)*(P φ x-φ x)| ≤ (2*R)/population n := by
      rw [abs_mul]
      exact (mul_le_mul (evidence_grid_mass_bounds n hs) hp (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : |r s*(P φ x-Q φ x)| ≤ eL := by
      rw [abs_mul]
      exact (mul_le_mul hr (hL hq) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 := abs_empiricalReplacementTest_sub_le M X a hWF x
    have heq : U-V = ((a-r s)*(P φ x-φ x) +
        r s*(P φ x-Q φ x)) +
        ((P (W (j+1)) x-P F x) + (P F x-Q F x)) := by unfold U V; ring
    rw [heq]
    refine (abs_add_le ..).trans ((add_le_add
      ((abs_add_le ..).trans (add_le_add h1 h2))
      ((abs_add_le ..).trans (add_le_add h3 (hF hq)))).trans_eq (by ring))
  have hm := mask_error (recordedPotentialCut (M.V ∘ X) a (M.V x)) (M.mass x < r s)
    (|r s-M.mass x| ≤ η+1/population n) (by positivity) (by positivity) hu hdiff
    (recordedGridCut_disagreement M n X hfit hs x)
  by_cases hP : recordedPotentialCut (M.V ∘ X) (r ((completed n s:ℝ)/population n)) (M.V x) <;>
    by_cases hQ : M.mass x < r s <;>
    simpa [markedGridUpdate, markedGridForcing, empiricalGridAction, markedForcing,
      positiveGenerator, cutTest, U, V, P, Q, a, j, hP, hQ] using hm

private theorem integral_update_difference {a b H w m c B : ℝ}
    (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ H) (hw : 0 ≤ w) (hc : 0 ≤ c) (hB : 0 ≤ B)
    {A G L F : ℝ → ℝ} (hA : IntegrableOn A (Ioo a b)) (hG : IntegrableOn G (Ioo a b))
    (hL : IntegrableOn L (Ioo 0 H)) (hF : IntegrableOn F (Ioo 0 H))
    (hLp : ∀ s, 0 ≤ L s) (hFp : ∀ s, 0 ≤ F s)
    (h : ∀ s ∈ Ioo a b, |A s-G s| ≤ c+L s+F s+(if |r s-m| ≤ w then B else 0)) :
    |(∫ s in Ioo a b, A s) - ∫ s in Ioo a b, G s| ≤
      c*H+B*(2*Real.exp H*w)+(∫ s in Ioo 0 H, L s)+∫ s in Ioo 0 H, F s := by
  let S := Ioo a b
  have hsub : S ⊆ Ioo 0 H := Ioo_subset_Ioo ha hb
  have hL' := hL.mono_set hsub
  have hF' := hF.mono_set hsub
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [S, Real.volume_Ioo]⟩
  have hconst := integrable_const (μ := volume.restrict S) c
  have hm : MeasurableSet {s : ℝ | |r s-m| ≤ w} :=
    measurableSet_le (by unfold r; fun_prop) measurable_const
  have hi : IntegrableOn (fun s => if |r s-m| ≤ w then B else 0) S :=
    (integrable_const (μ := volume.restrict S) B).indicator hm
  have hmono := integral_mono_ae (hA.sub hG).abs (((hconst.add hL').add hF').add hi)
    ((ae_restrict_mem measurableSet_Ioo).mono h)
  change (∫ s in S, |A s-G s|) ≤ ∫ s in S, c+L s+F s+(if |r s-m| ≤ w then B else 0) at hmono
  have h₁ := integral_add ((hconst.add hL').add hF') hi
  have h₂ := integral_add (hconst.add hL') hF'
  have h₃ := integral_add hconst hL'
  simp only [Pi.add_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃, setIntegral_const, smul_eq_mul] at hmono
  have hvol : volume.real S ≤ H := by simp only [S, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab)]; linarith
  have hLfull := setIntegral_mono_set hL (ae_of_all _ hLp) (Filter.Eventually.of_forall fun _ hx => hsub hx)
  have hFfull := setIntegral_mono_set hF (ae_of_all _ hFp) (Filter.Eventually.of_forall fun _ hx => hsub hx)
  have hstrip := recordedGridCut_strip_integral_le H m hw hB ha hb
  rw [← integral_sub hA hG]
  refine abs_integral_le_integral_abs.trans (hmono.trans ?_)
  linarith [mul_le_mul_of_nonneg_right hvol hc]

variable (hφ : Measurable φ) (bφ : ∀ x, |φ x| ≤ R)
include hφ bφ

/-- Pathwise truncation, mesh and fitted-cut errors at every recorded seed.
The two envelopes bound the replacement error on the mark and the
exact time-dependent continuation, respectively, on the physical cut. -/
theorem markedGridDefect_bound_of_envelopes (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (n : ℕ) (X : Label n → Point d) {η : ℝ} (hη : 0 ≤ η)
    (hfit : ∀ a ∈ Icc (0:ℝ) 1, |fittedMass M X a-a| ≤ η)
    {j : ℕ} (hj : j ≤ completed n H) (x : Point d) {L F : ℝ → ℝ}
    (hLi : IntegrableOn L (Ioo 0 H)) (hFi : IntegrableOn F (Ioo 0 H))
    (hLp : ∀ s, 0 ≤ L s) (hFp : ∀ s, 0 ≤ F s)
    (hL : ∀ s ∈ Ioo 0 H, M.mass x < r s →
      |empiricalReplacementTest M X (r ((completed n s:ℝ)/population n)) φ x -
        replacementTest M (r s) φ x| ≤ L s)
    (hF : ∀ s ∈ Ioo 0 H, M.mass x < r s →
      |empiricalReplacementTest M X (r ((completed n s:ℝ)/population n)) (markedCorrection M φ s H) x -
        replacementTest M (r s) (markedCorrection M φ s H) x| ≤ F s) :
    |markedGridDefect M φ X (completed n H) (fun i => markedCorrection M φ ((i:ℝ)/population n) H) j x| ≤
      ((4*R+2*R*H)*(1+H)+2*(2*R+2*R*H)*Real.exp H)*(η+1/population n) +
        (∫ s in Ioo 0 H, L s) + ∫ s in Ioo 0 H, F s := by
  have hR := (abs_nonneg _).trans (bφ x)
  let N := population n
  let k := completed n H
  let t (i : ℕ) := (i:ℝ)/N
  let W (i : ℕ) := markedCorrection M φ (t i) H
  let A (s : ℝ) := markedGridUpdate M φ X W (completed n s) x
  let G (s : ℝ) := r s * markedForcing M φ s x + positiveGenerator M s (markedCorrection M φ s H) x
  have hN : 0 < N := by unfold N population; positivity
  have ht (i : ℕ) : 0 ≤ t i := div_nonneg (Nat.cast_nonneg _) hN.le
  have hmono : Monotone t := fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hN.le
  have hk : t k ≤ H := (evidence_grid_time_bounds n hH).1
  have hjk := hmono hj
  have hsub : Ioo (t j) (t k) ⊆ Ioo 0 H := Ioo_subset_Ioo (ht j) hk
  have hAi : IntegrableOn A (Ioo (t j) (t k)) :=
    (integrableOn_evidence_grid_steps n k (fun i => markedGridUpdate M φ X W i x)).mono_set
      (Ioo_subset_Ioo_left (ht j))
  have hGi : IntegrableOn G (Ioo (t j) (t k)) :=
    (integrableOn_markedCorrectionGenerator hφ bφ M hH x).mono_set hsub
  have hpos : 0 ≤ (4*R+2*R*H)/N := by positivity
  have hwidth : 0 ≤ η+1/N := by positivity
  have hlocal (s) (hs : s ∈ Ioo (t j) (t k)) :
      |A s-G s| ≤ (4*R+2*R*H)/N+L s+F s+
        (if |r s-M.mass x| ≤ η+1/N then 2*R+2*R*H else 0) := by
    have hsH := hsub hs
    have hfloor := evidence_grid_time_bounds n hsH.1.le
    have hidx : completed n s < k := by
      apply Nat.floor_lt (mul_nonneg hN.le hsH.1.le) |>.mpr
      simpa [mul_comm] using (lt_div_iff₀ hN).mp hs.2
    have htime : t (completed n s+1) ≤ H := (hmono (Nat.succ_le_of_lt hidx)).trans hk
    have hnext : s ≤ t (completed n s+1) := by simpa only [t, Nat.cast_add, Nat.cast_one] using hfloor.2
    have hdist : t (completed n s+1)-s ≤ 1/N := by
      have hstart : t (completed n s) ≤ s := hfloor.1
      rw [show t (completed n s+1) = t (completed n s)+1/N by simp [t, Nat.cast_add, add_div]]
      linarith
    have hWF (y) : |W (completed n s+1) y - markedCorrection M φ s H y| ≤ (2*R+2*R*H)/N := by
      rw [abs_sub_comm]
      exact (abs_markedCorrection_start_sub_le hφ bφ M hsH.1.le hnext htime y).trans
        ((mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2*R+2*R*H)).trans_eq (by ring))
    have he := markedGridUpdate_error_le M bφ X hsH.1.le (show 0 ≤ 2*R*H by positivity) (A := (2*R+2*R*H)/N) (by positivity)
      (hLp s) (hFp s) x hfit W (markedCorrection M φ s H)
      (abs_markedCorrection_le M bφ (ht _) htime) hWF (hL s hsH) (hF s hsH)
    convert he using 1
    dsimp only [N]; ring
  have hz := integral_update_difference hjk (ht j) hk hwidth hpos (by positivity : 0 ≤ 2*R+2*R*H)
    hAi hGi hLi hFi hLp hFp hlocal
  have hT : |W k x| ≤ (2*R+2*R*H)/N := by
    have hrem : H - t k ≤ 1/N := by
      have h := (evidence_grid_time_bounds n hH).2
      change H ≤ ((k:ℝ)+1)/N at h
      rw [add_div] at h
      change H - (k:ℝ)/N ≤ 1/N; linarith
    have h := abs_markedCorrection_start_sub_le hφ bφ M (ht k) hk le_rfl x
    rw [markedCorrection_terminal M φ hH x,sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hrem (by positivity : 0 ≤ 2*R+2*R*H)).trans_eq (by ring))
  have heq := markedCorrection_eq_add_integral hφ bφ M (ht j) hjk hk x
  change W j x = W k x + ∫ s in Ioo (t j) (t k), G s at heq
  have hnum := evidence_setIntegral_grid_steps n j k hj (fun i => markedGridUpdate M φ X W i x)
  change (∫ s in Ioo (t j) (t k), A s) = _ at hnum
  change |(1/N)*(∑ i ∈ Finset.Ico j k, markedGridUpdate M φ X W i x) - W j x| ≤ _
  rw [← hnum, heq, sub_add_eq_sub_sub_swap]
  refine (abs_sub ..).trans ((add_le_add hz hT).trans ?_)
  have hηN : 1/N ≤ η+1/N := le_add_of_nonneg_left hη
  calc
    _ = ((4*R+2*R*H)*H + (2*R+2*R*H))*(1/N) + 2*(2*R+2*R*H)*Real.exp H*(η+1/N) +
        (∫ s in Ioo 0 H, L s) + ∫ s in Ioo 0 H, F s := by ring
    _ ≤ _ := by
      have hcoef : ((4*R+2*R*H)*H + (2*R+2*R*H))*(1/N) ≤ (4*R+2*R*H)*(1+H)*(η+1/N) :=
        mul_le_mul (by linarith) hηN (by positivity) (by positivity)
      dsimp only [N] at *
      linarith [hcoef]

/-- On the one calibration event, a common error bound for all accrued sites
and all starting cells. Both replacement errors are evaluated on the same row. -/
theorem markedGridDefect_bound (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (n : ℕ) (ω : Noise M.toSamplerData n) {η : ℝ} (hη : 0 ≤ η)
    (hfit : ∀ a ∈ Icc (0:ℝ) 1, |fittedMass M ω.1 a-a| ≤ η)
    {j : ℕ} (hj : j ≤ completed n H) {x : Point d}
    (hx : x ∈ recordedSites M.toSamplerData n ω (completed n H)) :
    |markedGridDefect M φ ω.1 (completed n H) (fun i => markedCorrection M φ ((i:ℝ)/population n) H) j x| ≤
      ((4*R+2*R*H)*(1+H)+2*(2*R+2*R*H)*Real.exp H)*(η+1/population n) +
        (∫ s in Ioo 0 H, recordedKernelError M H n ω s (fun _ => φ)) +
        (∫ s in Ioo 0 H, recordedKernelError M H n ω s (fun u => markedCorrection M φ (max 0 (min u H)) H)) := by
  let F := fun u => markedCorrection M φ (max 0 (min u H)) H
  have he (s : ℝ) (hs : s ∈ Ioo 0 H) : F s = markedCorrection M φ s H := by
    simp [F,min_eq_left hs.2.le,max_eq_right hs.1.le]
  have hL := integrableOn_recordedKernelError M H n ω (F := fun _ => φ)
    (hφ.comp measurable_snd)
    (fun _ _ => bφ)
  have hF := integrableOn_recordedKernelError M H n ω (F := F) (measurable_clampedMarkedCorrection hφ bφ M hH)
    (fun s hs y => by rw [he s hs]; exact abs_markedCorrection_le M bφ hs.1.le hs.2.le y)
  refine markedGridDefect_bound_of_envelopes hφ bφ M hH n ω.1 hη hfit hj x hL hF
    (fun _ => recordedKernelError_nonneg ..) (fun _ => recordedKernelError_nonneg ..) ?_ ?_
  · intro s _ hcut
    simpa only [ite_eq_left hcut] using le_recordedKernelError M H n ω s (fun _ => φ) hx
  · intro s hs hcut
    simpa only [ite_eq_left hcut, he s hs] using le_recordedKernelError M H n ω s F hx

omit hφ bφ in
private theorem correction_transfer (φ : Point d → ℝ) (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (A B : ∀ n, Noise M.toSamplerData n → ℝ)
    (hA : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ A n ω}) atTop (𝓝 0))
    (hB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ B n ω}) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hdef : ∀ n (ω : Noise M.toSamplerData n) (η : ℝ), 0 ≤ η →
      (∀ a ∈ Icc (0:ℝ) 1, |fittedMass M ω.1 a-a| ≤ η) →
      ∀ j ≤ completed n H, ∀ x ∈ recordedSites M.toSamplerData n ω (completed n H),
      |markedGridDefect M φ ω.1 (completed n H)
        (fun i => markedCorrection M φ ((i:ℝ)/population n) H) j x| ≤
        C*(η+1/population n) + A n ω + B n ω)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ∃ j ≤ completed n H, ∃ x ∈ recordedSites M.toSamplerData n ω (completed n H),
        ε ≤ |markedGridCorrection M φ ω.1 (completed n H-j) j x -
          markedCorrection M φ ((j:ℝ)/population n) H x|}) atTop (𝓝 0) := by
  let η := ε / ((2*C+3)*Real.exp H)
  have hη : 0 < η := by unfold η; positivity
  have hprob := (recordedFittedMass_consistent M hη).add ((hA η hη).add (hB η hη))
  rw [zero_add,zero_add] at hprob
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [(Tendsto.const_div_atTop hN (1 : ℝ)).eventually (gt_mem_nhds hη)] with n hn
  have hp : 0 < population n := by unfold population; positivity
  have ht : (completed n H : ℝ)/population n ≤ H := (div_le_iff₀ hp).mpr (by
    rw [mul_comm]; exact Nat.floor_le (mul_nonneg hp.le hH))
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)))
  rintro ω ⟨j,hj,x,hx,he⟩
  by_cases hfit : ∃ a ∈ Icc (0:ℝ) 1, η ≤ |fittedMass M ω.1 a-a|
  · exact Or.inl hfit
  right
  by_cases ha : η ≤ A n ω
  · exact Or.inl ha
  right
  by_contra hb
  have hf : ∀ a ∈ Icc (0:ℝ) 1, |fittedMass M ω.1 a-a| ≤ η :=
    fun a h => (lt_of_not_ge (fun e => hfit ⟨a,h,e⟩)).le
  have hX (i) : ω.1 i ∈ recordedSites M.toSamplerData n ω (completed n H) :=
    Or.inl ⟨i,rfl⟩
  have h := markedGridCorrection_sub_le_of_defect M φ ω.1 hX (hdef n ω η hη.le hf) j hj x hx
  have hbound : C*(η+1/population n)+A n ω+B n ω < η*(2*C+3) := by
    change 1/population n < η at hn
    change ¬ η ≤ B n ω at hb
    nlinarith [mul_le_mul_of_nonneg_left hn.le hC]
  apply (he.trans h).not_gt
  calc
    _ < η*(2*C+3)*Real.exp ((completed n H:ℝ)/population n) :=
      mul_lt_mul_of_pos_right hbound (Real.exp_pos _)
    _ ≤ η*(2*C+3)*Real.exp H := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (by positivity)
    _ = ε := by rw [mul_assoc,show η = ε / ((2*C+3)*Real.exp H) from rfl,div_mul_cancel₀ _ (by positivity)]

/-- Uniform consistency on the finite grid and all recorded sites up to H,
under the original run law. -/
theorem markedGridCorrection_consistent (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ∃ j ≤ completed n H, ∃ x ∈ recordedSites M.toSamplerData n ω (completed n H),
        ε ≤ |markedGridCorrection M φ ω.1 (completed n H-j) j x -
          markedCorrection M φ ((j:ℝ)/population n) H x|}) atTop (𝓝 0) := by
  have hR := (abs_nonneg _).trans (bφ 0)
  let F := fun u => markedCorrection M φ (max 0 (min u H)) H
  have hm : Measurable (Function.uncurry (fun _ : ℝ => φ)) :=
    hφ.comp measurable_snd
  have hL := recordedKernelError_integral_consistent M hH hm (B := R) (fun _ _ => bφ)
  have hF := recordedKernelError_integral_consistent M hH (F := F)
    (measurable_clampedMarkedCorrection hφ bφ M hH) (B := 2*R*H)
    (fun _ _ => abs_markedCorrection_le M bφ (le_max_left ..) (max_le hH (min_le_right ..)))
  refine correction_transfer φ M hH _ _ hL hF
    (C := (4*R+2*R*H)*(1+H)+2*(2*R+2*R*H)*Real.exp H) (by positivity) ?_ ε hε
  exact fun n ω _ hη hfit _ hj _ hx => markedGridDefect_bound hφ bφ M hH n ω hη hfit hj hx

end NestedSampling
