module

public import RefreshEnvelope
public import SimplexL2

/-! # Common cutoff cells for ordered strict refreshment products (G3.26 and G4.12) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- With D the ordered product of I + R and w the half-open strip indicator,
D w - w is the telescoping sum of the prefix envelopes applied to R w.
The outer strict cut contributes one further w. -/
def refreshCutoffEnvelope (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (l u : ℝ) (x : Point d) : ℝ :=
  let w := (M.mass ⁻¹' Ico l u).indicator (1 : Point d → ℝ)
  2 * refreshEnvelope Rs w x - w x

private theorem strip_unit (M : Model d) (l u : ℝ) :
    let w := (M.mass ⁻¹' Ico l u).indicator (1 : Point d → ℝ)
    Measurable w ∧ 0 ≤ w ∧ ∀ x, |w x| ≤ 1 := by
  intro w
  refine ⟨measurable_one.indicator (M.measurable_mass measurableSet_Ico), ?_, ?_⟩
  all_goals intro x; by_cases h : M.mass x ∈ Ico l u <;> simp [w,h]

/-- Extract the identity term before bounding the remaining positive terms. -/
private theorem refreshEnvelope_remainder (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) {w : Point d → ℝ} (hm : Measurable w)
    (hp : 0 ≤ w) (hb : ∀ x, |w x| ≤ 1) (x : Point d) :
    refreshEnvelope Rs w x - w x ∈ Icc 0 (2^Rs.length - 1) := by
  induction Rs with
  | nil => simp [refreshEnvelope]
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    obtain ⟨_,hn,hb'⟩ := refreshEnvelope_properties Rs hRs hm hp hb
    have hi : 0 ≤ ∫ y, refreshEnvelope Rs w y ∂R x := integral_nonneg hn
    have hj : |∫ y, refreshEnvelope Rs w y ∂R x| ≤ 2^Rs.length := by
      simpa using norm_integral_le_of_norm_le_const (μ := R x) (f := refreshEnvelope Rs w)
        (ae_of_all _ hb')
    change refreshEnvelope Rs w x + (∫ y, refreshEnvelope Rs w y ∂R x) - w x ∈ _
    rw [List.length_cons,pow_succ]
    constructor
    · linarith [(ih hRs).1]
    · linarith [(ih hRs).2,(abs_le.mp hj).2]

theorem refreshCutoffEnvelope_properties (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (l u : ℝ) :
    Measurable (refreshCutoffEnvelope M Rs l u) ∧
      ∀ x, refreshCutoffEnvelope M Rs l u x ∈ Icc 0 (2^(Rs.length+1)-1) := by
  obtain ⟨hm,hp,hb⟩ := strip_unit M l u
  have h := refreshEnvelope_properties Rs hRs hm hp hb
  refine ⟨(h.1.const_mul 2).sub hm, fun x => ?_⟩
  have he := refreshEnvelope_remainder Rs hRs hm hp hb x
  have hn := hp x
  simp only [Pi.zero_apply] at hn
  simp only [refreshCutoffEnvelope,pow_succ]
  constructor <;> linarith [he.1,he.2,(abs_le.mp (hb x)).2]

/-- Exact prior mean, including the first and last cells of the unit mass interval. -/
theorem integral_refreshCutoffEnvelope (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (hπ : ∀ R ∈ Rs, R.Invariant M.prior)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    (∫ x, refreshCutoffEnvelope M Rs l u x ∂M.prior) = (2^(Rs.length+1)-1)*(u-l) := by
  let w := (M.mass ⁻¹' Ico l u).indicator (1 : Point d → ℝ)
  obtain ⟨hm,hp,hb⟩ := strip_unit M l u
  obtain ⟨he,_,hb'⟩ := refreshEnvelope_properties Rs hRs hm hp hb
  have hi : Integrable w M.prior := .of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)
  have hj : Integrable (refreshEnvelope Rs w) M.prior :=
    .of_bound he.aestronglyMeasurable _ (ae_of_all _ hb')
  have hw : (∫ x, w x ∂M.prior) = u-l := by
    unfold w
    rw [integral_indicator_one (M.measurable_mass measurableSet_Ico),
      ← map_measureReal_apply M.measurable_mass measurableSet_Ico, M.map_mass,
      measureReal_restrict_apply measurableSet_Ico]
    apply le_antisymm
    · apply (measureReal_mono inter_subset_left (by simp)).trans
      simp [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hlu)]
    · have hs : Ioo l u ⊆ Ico l u ∩ Ioo 0 1 :=
        subset_inter Ioo_subset_Ico_self (Ioo_subset_Ioo hl hu)
      apply le_trans _ (measureReal_mono hs (measure_ne_top_of_subset inter_subset_left (by simp)))
      simp [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hlu)]
  change (∫ x, 2 * refreshEnvelope Rs w x - w x ∂M.prior) = _
  rw [integral_sub (hj.const_mul 2) hi,integral_const_mul,
    integral_refreshEnvelope M Rs hRs hπ hm hp hb,hw,pow_succ]
  ring

theorem lpNorm_refreshCutoffEnvelope_le (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (hπ : ∀ R ∈ Rs, R.Invariant M.prior)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    lpNorm (refreshCutoffEnvelope M Rs l u) 2 M.prior ≤
      (2^(Rs.length+1)-1)*Real.sqrt (u-l) := by
  let E := refreshCutoffEnvelope M Rs l u
  let K : ℝ := 2^(Rs.length+1)-1
  obtain ⟨hm,h⟩ := refreshCutoffEnvelope_properties M Rs hRs l u
  have hK : 0 ≤ K := (h 0).1.trans (h 0).2
  have hL : MemLp E 2 M.prior := .of_bound hm.aestronglyMeasurable K
    (ae_of_all _ fun x => (abs_of_nonneg (h x).1).trans_le (h x).2)
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg hK (Real.sqrt_nonneg _))).mp
  rw [lpNorm_two_sq_eq_integral_sq _ hm, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hlu)]
  calc
    _ ≤ ∫ x, K * E x ∂M.prior := integral_mono hL.integrable_sq
      ((hL.integrable (by norm_num)).const_mul _) (fun x => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (h x).2 (h x).1)
    _ = K * ∫ x, E x ∂M.prior := integral_const_mul _ _
    _ = K * (K * (u-l)) := congrArg (K * ·) (integral_refreshCutoffEnvelope M Rs hRs hπ hl hlu hu)
    _ = _ := by change K*(K*(u-l)) = K^2*(u-l); ring

/-- Both arguments can change in the same step. When the decisions disagree the
destination lies inside the strip, so the identity term there already pays for
the full difference of two unit-bounded values. -/
private theorem refresh_payoff_change (M : Model d) {l u a b : ℝ} (ha : a ∈ Icc l u)
    (hb : b ∈ Icc l u) {f g D : Point d → ℝ} (bf : ∀ x, |f x| ≤ 1) (bg : ∀ x, |g x| ≤ 1)
    (hD : ∀ x, 0 ≤ D x - (M.mass ⁻¹' Ico l u).indicator (1 : Point d → ℝ) x)
    (hfg : ∀ x, |f x - g x| ≤ 2 * (D x - (M.mass ⁻¹' Ico l u).indicator (1 : Point d → ℝ) x))
    (x y : Point d) :
    |(if M.mass y < a then f y else f x) - (if M.mass y < b then g y else g x)| ≤
      2 * (D x - (M.mass ⁻¹' Ico l u).indicator (1 : Point d → ℝ) x) + 2 * D y := by
  by_cases h : M.mass y ∈ Ico l u
  · have hy : 0 ≤ D y - 1 := by simpa [h] using hD y
    apply (abs_sub ..).trans
    have h1 : |if M.mass y < a then f y else f x| ≤ 1 := by split <;> exact bf _
    have h2 : |if M.mass y < b then g y else g x| ≤ 1 := by split <;> exact bg _
    linarith [hD x]
  · have hy : 0 ≤ D y := by simpa [h] using hD y
    by_cases h' : M.mass y < l
    · rw [ite_eq_left (h'.trans_le ha.1),ite_eq_left (h'.trans_le hb.1)]
      have hd : |f y - g y| ≤ 2 * D y := by simpa [h] using hfg y
      linarith [hD x]
    · have hu : u ≤ M.mass y := le_of_not_gt fun h'' => h ⟨le_of_not_gt h',h''⟩
      rw [ite_eq_right (not_lt.mpr (ha.2.trans hu)),ite_eq_right (not_lt.mpr (hb.2.trans hu))]
      linarith [hfg x]

/-- The change of the replacement alone, before applying the outer strict cut. -/
theorem abs_refreshProduct_sub_le (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) {l u a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (x : Point d) :
    let w := (M.mass ⁻¹' Ico l u).indicator (1 : Point d → ℝ)
    |refreshProduct M Rs a f x - refreshProduct M Rs b f x| ≤
      2 * (refreshEnvelope Rs w x - w x) := by
  intro w
  induction Rs generalizing x with
  | nil => simp [refreshProduct,refreshEnvelope]
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    obtain ⟨hm,hp,hw⟩ := strip_unit M l u
    let D := refreshEnvelope Rs w
    let F := fun t => refreshProduct M Rs t f
    let G := fun t y => if M.mass y < t then F t y else F t x
    have bF t := abs_refreshProduct_le M Rs hRs t bf
    have hi (t : ℝ) : Integrable (G t) (R x) := by
      refine .of_bound (Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
        (measurable_refreshProduct M Rs hRs t hf) measurable_const).aestronglyMeasurable 1
          (ae_of_all _ fun y => ?_)
      unfold G
      split <;> exact bF t _
    obtain ⟨hd,_,bd⟩ := refreshEnvelope_properties Rs hRs hm hp hw
    have hj : Integrable D (R x) := .of_bound hd.aestronglyMeasurable _ (ae_of_all _ bd)
    change |(∫ y, G a y ∂R x) - ∫ y, G b y ∂R x| ≤ 2 * (D x + (∫ y, D y ∂R x) - w x)
    rw [← integral_sub (hi a) (hi b), ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ y, 2 * (D x - w x) + 2 * D y ∂R x :=
        norm_integral_le_of_norm_le ((integrable_const _).add (hj.const_mul _))
          (ae_of_all _ (refresh_payoff_change M ha hb (bF a) (bF b)
            (fun y => (refreshEnvelope_remainder Rs hRs hm hp hw y).1) (ih hRs) x))
      _ = _ := by
        rw [integral_add (integrable_const _) (hj.const_mul _), integral_const_mul 2 D]
        simp
        ring

/-- Uniform cell envelope for the entire inflow letter. The same two mass
parameters control the outer cut and every attempted move, including ties. -/
theorem abs_cutTest_refreshProduct_sub_le (M : Model d)
    (Rs : List (Kernel (Point d) (Point d))) (hRs : ∀ R ∈ Rs, IsMarkovKernel R)
    {l u a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (x : Point d) :
    |cutTest M a (refreshProduct M Rs a f) x - cutTest M b (refreshProduct M Rs b f) x| ≤
      refreshCutoffEnvelope M Rs l u x := by
  let w := (M.mass ⁻¹' Ico l u).indicator (1 : Point d → ℝ)
  obtain ⟨hm,hp,hw⟩ := strip_unit M l u
  have hs : w x ≤ refreshCutoffEnvelope M Rs l u x := by
    change w x ≤ 2 * refreshEnvelope Rs w x - w x
    have h : 0 ≤ refreshEnvelope Rs w x - w x :=
      (refreshEnvelope_remainder Rs hRs hm hp hw x).1
    linarith
  have hn : 0 ≤ w x := hp x
  unfold cutTest
  split_ifs with h₁ h₂ h₃
  · have h : |refreshProduct M Rs a f x - refreshProduct M Rs b f x| ≤
        2 * (refreshEnvelope Rs w x - w x) := abs_refreshProduct_sub_le M Rs hRs ha hb hf bf x
    change _ ≤ 2 * refreshEnvelope Rs w x - w x
    linarith
  · have hy : M.mass x ∈ Ico l u := ⟨hb.1.trans (le_of_not_gt h₂),h₁.trans_le ha.2⟩
    rw [sub_zero]
    exact (abs_refreshProduct_le M Rs hRs a bf x).trans (by simpa [w,hy] using hs)
  · have hy : M.mass x ∈ Ico l u := ⟨ha.1.trans (le_of_not_gt h₁),h₃.trans_le hb.2⟩
    rw [zero_sub,abs_neg]
    exact (abs_refreshProduct_le M Rs hRs b bf x).trans (by simpa [w,hy] using hs)
  · simpa using hn.trans hs

end NestedSampling
