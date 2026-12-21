module

public import ParticleFamilyMoments

/-! # The diagonal family statistic

The number of slot changes controls the total absolute change in all family
counts. Cauchy–Schwarz then controls the change of the sum of squares by
the average cubed record count on the same realization.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

def familyGram (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  (∑ a, familyLiveCount S n (completed n t) a ω ^ 2) / population n

def familyEnvelope (H : ℝ) (p n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (∑ a, familyRecordCount S n (completed n H) a ω ^ p) / population n

theorem familyEnvelope_nonneg (H : ℝ) (p n : ℕ) (ω : Noise M.toSamplerData n) :
    0 ≤ familyEnvelope S H p n ω :=
  div_nonneg (Finset.sum_nonneg fun a _ => pow_nonneg
    (zero_le_one.trans (familyRecordCount_bounds S n _ a ω).1) p) (by unfold population; positivity)

theorem measurable_familyGram (n : ℕ) (t : ℝ) : Measurable (fun ω => familyGram S n ω t) :=
  (Finset.measurable_fun_sum _ fun a _ =>
    ((measurable_familyLiveCount S n (completed n t) a).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl).pow_const 2).div_const _

theorem familyLiveCount_nonneg (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    0 ≤ familyLiveCount S n k a ω :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem familyRecordCount_mono (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    Monotone fun k => familyRecordCount S n k a ω := by
  apply monotone_nat_of_le_succ
  intro k
  rw [familyRecordCount_succ]
  exact le_add_of_nonneg_right (familyIncrement_bounds S n k a ω).1

theorem familyGram_bounds (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : t ≤ H) :
    familyGram S n ω t ∈ Icc 0 (familyEnvelope S H 2 n ω) := by
  have hN : 0 ≤ population n := by unfold population; positivity
  have hk : completed n t ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left ht hN)
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN,?_⟩
  apply div_le_div_of_nonneg_right _ hN
  exact Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (familyLiveCount_nonneg S n _ a ω)
    ((familyLiveCount_le_record S n _ a ω).trans (familyRecordCount_mono S n a ω hk)) 2

theorem familyLiveCount_l1 (n : ℕ) (ω : Noise M.toSamplerData n) {k l : ℕ} (hl : k ≤ l) :
    ∑ a, |familyLiveCount S n l a ω - familyLiveCount S n k a ω| ≤ 2*((l:ℝ)-k) := by
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    let u := family S n ω l (parentLabel S n l ω)
    let v := family S n ω l (victimLabel S n l ω)
    have hs (a : Label n) : |familyLiveCount S n (l+1) a ω - familyLiveCount S n l a ω| ≤
        (if u = a then 1 else 0) + (if v = a then 1 else 0) := by
      rw [familyLiveCount_succ, familyLiveCount_eq S n l,add_sub_add_right_eq_sub]
      change |(if u = a then (1:ℝ) else 0) - (if v = a then 1 else 0)| ≤ _
      split_ifs <;> norm_num
    apply (Finset.sum_le_sum fun a _ => (abs_sub_le _ (familyLiveCount S n l a ω) _).trans
      (add_le_add (hs a) le_rfl)).trans
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Nat.cast_succ]
    linarith

private theorem sq_sub_sq_le {x y D : ℝ} (hx : x ∈ Icc 0 D) (hy : y ∈ Icc 0 D) :
    (x^2-y^2)^2 ≤ |x-y| * (4*D^3) := by
  have hd := hx.1.trans hx.2
  have he : |x-y| ≤ D := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have h1 := pow_le_pow_left₀ (add_nonneg hx.1 hy.1)
    (by linarith [hx.2,hy.2] : x+y ≤ 2*D) 2
  rw [sq_sub_sq,mul_pow,← sq_abs (x-y)]
  have h2 : |x-y|^2 ≤ |x-y| * D := by
    rw [sq]; exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  exact (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)

private theorem gram_diff_le (n : ℕ) (ω : Noise M.toSamplerData n) {t s : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) :
    (familyGram S n ω t - familyGram S n ω s)^2 ≤
      8*(|t-s|+1/population n)*familyEnvelope S H 3 n ω := by
  let N := population n
  let k := completed n s
  let l := completed n t
  have hn : 0 < N := by dsimp [N,population]; positivity
  have hkl : k ≤ l := Nat.floor_mono (mul_le_mul_of_nonneg_left hst hn.le)
  have hl : l ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left ht hn.le)
  let X a := familyLiveCount S n l a ω
  let Y a := familyLiveCount S n k a ω
  let D a := familyRecordCount S n (completed n H) a ω
  have hm a : X a ∈ Icc 0 (D a) := ⟨familyLiveCount_nonneg S n l a ω,
    (familyLiveCount_le_record S n l a ω).trans (familyRecordCount_mono S n a ω hl)⟩
  have hm' a : Y a ∈ Icc 0 (D a) := ⟨familyLiveCount_nonneg S n k a ω,
    (familyLiveCount_le_record S n k a ω).trans (familyRecordCount_mono S n a ω (hkl.trans hl))⟩
  have hd (a) : 0 ≤ D a := (hm a).1.trans (hm a).2
  have he := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun a => X a^2-Y a^2) (f := fun a => |X a-Y a|) (g := fun a => 4*D a^3)
    (fun _ _ => abs_nonneg _) (fun a _ => by have := hd a; positivity)
    (fun a _ => sq_sub_sq_le (hm a) (hm' a))
  have hi : (l:ℝ)-k ≤ N*(t-s)+1 := by
    have h₁ : (l:ℝ) ≤ N*t := Nat.floor_le (mul_nonneg hn.le (hs.trans hst))
    have h₂ : N*s < k+1 := Nat.lt_floor_add_one _
    linarith
  have hu : ∑ a, |X a-Y a| ≤ 2*(N*(t-s)+1) :=
    (familyLiveCount_l1 S n ω hkl).trans (mul_le_mul_of_nonneg_left hi (by norm_num))
  rw [← Finset.mul_sum] at he
  have hpos : 0 ≤ ∑ a, D a^3 := Finset.sum_nonneg fun a _ => pow_nonneg (hd a) _
  change ((∑ a, X a^2)/N - (∑ a, Y a^2)/N)^2 ≤ 8*(|t-s|+1/N)*((∑ a, D a^3)/N)
  rw [← sub_div,div_pow,← Finset.sum_sub_distrib,abs_of_nonneg (sub_nonneg.mpr hst)]
  apply (div_le_div_of_nonneg_right (he.trans
    (mul_le_mul_of_nonneg_right hu (by positivity))) (sq_nonneg N)).trans_eq
  field_simp
  ring

/-- A deterministic time modulus. Its random factor has all integer moments. -/
theorem familyGram_modulus (n : ℕ) (ω : Noise M.toSamplerData n) {t s : ℝ}
    (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H) :
    (familyGram S n ω t - familyGram S n ω s)^2 ≤
      8*(|t-s|+1/population n)*familyEnvelope S H 3 n ω := by
  rcases le_total s t with h|h
  · exact gram_diff_le S n ω hs.1 h ht.2
  · rw [sub_sq_comm,abs_sub_comm]
    exact gram_diff_le S n ω ht.1 h hs.2

theorem clockFit_floor_error (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    clockFit S n ω t - (familyGram S n ω t - 1 - t) ∈ Icc 0 (1 / population n) := by
  have hN : 0 < population n := by unfold population; positivity
  rw [clockFit_eq,familyGram,sub_sub_sub_cancel_left]
  constructor
  · apply sub_nonneg.mpr
    exact (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le ht))
  · rw [sub_div' hN.ne',div_le_div_iff_of_pos_right hN]
    unfold completed
    linarith [Nat.lt_floor_add_one (population n*t)]

theorem clockFit_bound (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : t ∈ Icc 0 H) :
    |clockFit S n ω t| ≤ familyEnvelope S H 2 n ω + (1+H) := by
  have hN : 0 < population n := by unfold population; positivity
  have hk : (completed n t : ℝ) / population n ≤ t :=
    (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le ht.1))
  rw [clockFit_eq]
  change |familyGram S n ω t - 1 - _| ≤ _
  rw [sub_sub]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (familyGram_bounds S n ω ht.2).1, abs_of_nonneg (by positivity)]
  exact add_le_add (familyGram_bounds S n ω ht.2).2 (add_le_add le_rfl (hk.trans ht.2))

theorem clockFit_right (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    ContinuousWithinAt (clockFit S n ω) (Ici t) t := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_completed_eq_right n t] with u hu
  simp only [clockFit,hu]

theorem measurable_clockFit_sup (hH : 0 ≤ H) (n : ℕ) :
    Measurable (supError H (clockFit S n)) :=
  measurable_supError_of_right hH (fun t _ => measurable_clockFit S n t)
    (fun ω t _ => clockFit_right S n ω t) (fun ω => ⟨_,fun _ ht => clockFit_bound S n ω ht⟩)

private theorem envelope_add_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (q : ℕ) :
    (x+y)^q ≤ 2^q*(x^q+y^q) := by
  rcases le_total x y with h|h
  · apply (pow_le_pow_left₀ (add_nonneg hx hy) (by linarith : x+y ≤ 2*y) q).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hx _)) (by positivity)
  · apply (pow_le_pow_left₀ (add_nonneg hx hy) (by linarith : x+y ≤ 2*x) q).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hy _)) (by positivity)

theorem familyEnvelope_moment_bound (hH : 0 ≤ H) (p q n : ℕ)
    {X : Noise M.toSamplerData n → ℝ} (hm : Measurable X)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ ω, |X ω| ≤ familyEnvelope S H p n ω + c) :
    Integrable (fun ω => X ω ^ q) (runLaw M.toSamplerData n) ∧
      (∫ ω, X ω ^ q ∂runLaw M.toSamplerData n) ≤
      2^q*(Real.exp (2*H*(2^(p*q)-1)) + c^q) := by
  let μ := runLaw M.toSamplerData n
  let A := familyEnvelope S H p n
  let Y := fun ω => 2^q*(A ω^q+c^q)
  have hdom (ω) : ‖X ω ^ q‖ ≤ Y ω := by
    rw [Real.norm_eq_abs,abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hb ω) q).trans
      (envelope_add_pow (familyEnvelope_nonneg S H p n ω) hc q)
  obtain ⟨hi,he⟩ := familyRecordCount_average_pow S hH p q n
  have hi' : Integrable (fun ω => A ω^q) μ := hi
  have hy : Integrable Y μ := (hi'.add (integrable_const _)).const_mul _
  have hx := hy.mono' (hm.pow_const q).aestronglyMeasurable (ae_of_all _ hdom)
  refine ⟨hx,(integral_mono hx hy fun ω => (le_abs_self _).trans (hdom ω)).trans ?_⟩
  rw [show Y = fun ω => 2^q*(A ω^q+c^q) from rfl,integral_const_mul,
    integral_add hi' (integrable_const _),integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity)

/-- All integer moments of the time supremum of the estimate itself. -/
theorem clockFit_sup_moments (hH : 0 ≤ H) (q n : ℕ) :
    Integrable (fun ω => supError H (clockFit S n) ω ^ q) (runLaw M.toSamplerData n) ∧
      (∫ ω, supError H (clockFit S n) ω ^ q ∂runLaw M.toSamplerData n) ≤
        2^q*(Real.exp (2*H*(2^(2*q)-1)) + (1+H)^q) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  refine familyEnvelope_moment_bound S hH 2 q n (measurable_clockFit_sup S hH n)
    (by positivity) (fun ω => ?_)
  rw [abs_of_nonneg (show 0 ≤ supError H (clockFit S n) ω from Real.iSup_nonneg fun _ => abs_nonneg _)]
  exact ciSup_le fun t : ClockInterval H => clockFit_bound S n ω t.2

end ParticleReview
