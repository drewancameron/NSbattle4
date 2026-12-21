module

public import ParticleSupportedEquation
public import ParticleStrip
public import ParticleHitCenter
import Mathlib.MeasureTheory.Integral.Average

/-! # The time discretisation error at a fixed historical position

The ordered replacement can have atoms. We select one time in each open cell
for the absolute error at one position, and only sum over positions after
applying the strip estimate to this entire sequence of times.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t B : ℝ} {U : ℝ → Point d → ℝ}

def familyGrid (n j : ℕ) := (j:ℝ) / population n

theorem familyGrid_mem {n j : ℕ} (ht : 0 ≤ t) (hj : j ≤ completed n t) :
    familyGrid n j ∈ Icc 0 t := by
  have hN : 0 < population n := by unfold population; positivity
  exact ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_iff₀' hN).mpr
    ((Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg hN.le ht)))⟩

theorem familyGrid_step (n j : ℕ) :
    familyGrid n (j+1) - familyGrid n j = 1/population n := by
  simp [familyGrid, ← sub_div]

/-- Analytic inputs for one slot of the pair recursion. -/
structure FamilyCurve (t : ℝ) (U : ℝ → Point d → ℝ) (B : ℝ) : Prop where
  time : 0 ≤ t
  pos : 0 ≤ B
  meas : ∀ s ∈ Icc 0 t, Measurable (U s)
  bound : ∀ s ∈ Icc 0 t, ∀ x, |U s x| ≤ B
  lip : ∀ s ∈ Icc 0 t, ∀ v ∈ Icc 0 t, ∀ x, |U s x - U v x| ≤ B * |s-v|
  cell : ∀ s v, 0 ≤ s → s ≤ v → v ≤ t → ∀ x,
    IntegrableOn (fun z => supportedStep S z (U z) x) (Ioo s v) ∧
    U s x - U v x = ∫ z in Ioo s v, supportedStep S z (U z) x

theorem familyCurve_cut (ht : 0 ≤ t) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (bf : ∀ x, |f x| ≤ C) (hC : 2*C*Real.exp (2*t) ≤ B) :
    FamilyCurve S t (fun s => refreshBackward M S.moves s t (cutTest M (r t) f)) B ∧
      refreshBackward M S.moves t t (cutTest M (r t) f) = cutTest M (r t) f := by
  let F := cutTest M (r t) f
  obtain ⟨hm,hb⟩ := movingCut_test_bound M hf bf (r t)
  have hz (x) (hx : r t ≤ M.mass x) : F x = 0 := ite_eq_right hx.not_gt
  have hc := (abs_nonneg _).trans (bf 0)
  refine ⟨⟨ht,le_trans (by positivity) hC,?_,?_,?_,?_⟩,?_⟩
  · exact fun s hs => (refreshBackwardRegular_of_model M S.moves S.markov_moves t F
      hm ⟨_,hb⟩ s t hs.1 hs.2 le_rfl).1
  · intro s hs x
    refine (S.abs_backward_le_exp hs.1 hs.2 hb x).trans (le_trans ?_ hC)
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith [hs.1]))
      (Real.exp_pos _).le (by positivity)
  · exact fun s hs v hv x => (S.abs_backward_sub_le hm hb hs hv x).trans
      (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
  · intro s v hs hsv hv x
    let G z := supportedStep S z (refreshBackward M S.moves z t F) x
    have hi (u) (hu : 0 ≤ u) (hut : u ≤ t) : IntervalIntegrable G volume u t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hut).mpr
        (integrableOn_backward_supported S hu hz hm hb x)
    have h1 := hi s hs (hsv.trans hv)
    have h2 := hi v (hs.trans hsv) hv
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hsv).mp (h1.trans h2.symm),?_⟩
    have he := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2.symm) h2
    rw [intervalIntegral.integral_of_le hsv,intervalIntegral.integral_of_le hv,
      intervalIntegral.integral_of_le (hsv.trans hv)] at he
    simp only [integral_Ioc_eq_integral_Ioo] at he
    change refreshBackward M S.moves s t F x - refreshBackward M S.moves v t F x = ∫ z in Ioo s v, G z
    rw [backward_supported_eq_first S hs (hsv.trans hv) hz hm hb,
      backward_supported_eq_first S (hs.trans hsv) hv hz hm hb]
    dsimp only [G,F] at *
    rw [← he]
    ring
  · funext x
    simpa using backward_supported_eq_first S ht le_rfl hz hm hb x

private theorem refresh_uniform {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ B)
    {C : ℝ} (h : ∀ x, |f x - g x| ≤ C) (a : ℝ) (x : Point d) :
    |refreshProduct M S.moves a f x - refreshProduct M S.moves a g x| ≤ C := by
  let ν := Measure.pi (fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw)
  have hw : Measurable (S.walk a x) := S.measurable_walk measurable_const measurable_const measurable_id
  have hi : Integrable (fun w => f (S.walk a x w)) ν :=
    .of_bound (hf.comp hw).aestronglyMeasurable B (ae_of_all _ fun w => bf _)
  have hj : Integrable (fun w => g (S.walk a x w)) ν :=
    .of_bound (hg.comp hw).aestronglyMeasurable B (ae_of_all _ fun w => bg _)
  rw [← S.integral_walk a x f hf bf,← S.integral_walk a x g hg bg,← integral_sub hi hj,
    ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun w => h _)).trans_eq (by simp)

private theorem cell_sample {s v : ℝ} (h : s < v) {G : ℝ → ℝ} (hi : IntegrableOn G (Ioo s v))
    (z : ℝ) : ∃ y ∈ Ioo s v, |(∫ x in Ioo s v, G x) - (v-s)*z| ≤ (v-s)*|G y - z| := by
  let μ := volume.restrict (Ioo s v)
  have : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioo]⟩
  have hn : μ ≠ 0 := by
    intro hz
    have he := congrArg (fun m : Measure ℝ => m univ) hz
    simp [μ,Real.volume_Ioo] at he
    exact h.not_ge he
  have hm : μ (Ioo s v)ᶜ = 0 := by simp [μ, Measure.restrict_apply]
  have ha : Integrable (fun x => |G x - z|) μ := (hi.sub (integrable_const z)).abs
  obtain ⟨y,hy,hb⟩ := exists_notMem_null_average_le hn ha hm
  refine ⟨y,notMem_compl_iff.mp hy,?_⟩
  rw [show μ = volume.restrict (Ioo s v) from rfl,setAverage_eq,
    Real.volume_real_Ioo_of_le h.le,smul_eq_mul,inv_mul_le_iff₀ (sub_pos.mpr h)] at hb
  have he := abs_integral_le_integral_abs (μ := volume.restrict (Ioo s v)) (f := fun x => G x - z)
  rw [integral_sub hi (integrable_const _),setIntegral_const,Real.volume_real_Ioo_of_le h.le,
    smul_eq_mul] at he
  exact he.trans hb

def familyCellError (n j : ℕ) (q : ℝ) (U : ℝ → Point d → ℝ) (x : Point d) :=
  U (familyGrid n j) x - U (familyGrid n (j+1)) x -
    (1 / population n) * cutTest M (r (familyGrid n j))
      (refreshProduct M S.moves q (U (familyGrid n (j+1)))) x

private theorem cell_cut {a b η : ℝ} (h : |a-b| ≤ η)
    {f g : Point d → ℝ} (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ B)
    (x : Point d) :
    |cutTest M a f x - cutTest M b g x| ≤
      |f x - g x| + (if |M.mass x-b| ≤ η then B else 0) := by
  have hp := (abs_nonneg _).trans (hf x)
  have h₁ := abs_le.mp h
  by_cases hx : |M.mass x-b| ≤ η
  · rw [ite_eq_left hx]
    unfold cutTest
    split_ifs
    · exact le_add_of_nonneg_right hp
    · rw [sub_zero]; exact (hf x).trans (le_add_of_nonneg_left (abs_nonneg _))
    · rw [zero_sub,abs_neg]; exact (hg x).trans (le_add_of_nonneg_left (abs_nonneg _))
    · simp; positivity
  · rw [ite_eq_right hx,add_zero]
    unfold cutTest
    split_ifs with h₂ h₃ h₄
    · exact le_rfl
    · exact (hx (abs_le.mpr ⟨by linarith,by linarith⟩)).elim
    · exact (hx (abs_le.mpr ⟨by linarith,by linarith⟩)).elim
    · simp

/-- Accumulated absolute cell error at one position, with a common bound
independent of that position. The cuts q can be chosen after seeing the run. -/
theorem familyCellError_sum (h : FamilyCurve S t U B) (n : ℕ) (q : ℕ → ℝ)
    {η : ℝ} (hη : 1 / population n ≤ η)
    (hq : ∀ j < completed n t, |q j - r (familyGrid n j)| ≤ η) (x : Point d) :
    (∑ j ∈ Finset.range (completed n t), |familyCellError S n j (q j) U x|) ≤
      ((2 ^ S.moves.length - 1) * (2*B) + B) * (2 * η / r t + 1 / population n)
        + t * B / population n := by
  let N := population n
  let K := completed n t
  let s := familyGrid n
  have hN : 0 < N := by unfold N population; positivity
  have hB := h.pos
  have ht := h.time
  have hη' : 0 ≤ η := le_trans (by positivity : 0 ≤ 1/N) hη
  let G (v : ℝ) := supportedStep S v (U v) x
  let z (j : ℕ) := cutTest M (r (s j)) (refreshProduct M S.moves (q j) (U (s (j+1)))) x
  have hs (j : ℕ) : s j < s (j+1) :=
    sub_pos.mp (by rw [show s = familyGrid n from rfl,familyGrid_step]; unfold population; positivity)
  have hex (j : ℕ) : ∃ y : ℝ, j < K → y ∈ Ioo (s j) (s (j+1)) ∧
      |familyCellError S n j (q j) U x| ≤ 1/N*|G y - z j| := by
    by_cases hj : j < K
    · obtain ⟨hi,he⟩ := h.cell _ _ (familyGrid_mem ht hj.le).1 (hs j).le (familyGrid_mem ht hj).2 x
      obtain ⟨y,hy,hv⟩ := cell_sample (hs j) hi (z j)
      refine ⟨y,fun _ => ⟨hy,?_⟩⟩
      rw [familyCellError,he]
      dsimp only [s] at hv
      rw [familyGrid_step] at hv
      exact hv
    · exact ⟨0,fun hj' => (hj hj').elim⟩
  choose v hv using hex
  have hv' (j : ℕ) (hj : j < K) : v j ∈ Icc 0 t :=
    ⟨(familyGrid_mem ht hj.le).1.trans (hv j hj).1.1.le,
      (hv j hj).1.2.le.trans (familyGrid_mem ht hj).2⟩
  have hv₁ (j : ℕ) (hj : j < K) : |r (v j) - r (s j)| ≤ η := by
    apply (r_lipschitz (hv' j hj).1 (familyGrid_mem ht hj.le).1).trans
    rw [abs_of_nonneg (sub_nonneg.mpr (hv j hj).1.1.le)]
    exact (sub_le_sub (hv j hj).1.2.le le_rfl).trans
      ((familyGrid_step n j).trans_le hη)
  let F (j : ℕ) := U (s (min (j+1) K))
  have hm (j) : Measurable (F j) := h.meas _ (familyGrid_mem ht (min_le_right _ K))
  have hb (j) : ∀ y, |F j y| ≤ B := h.bound _ (familyGrid_mem ht (min_le_right _ K))
  let D (j : ℕ) := |refreshProduct M S.moves (r (v j)) (F j) x -
    refreshProduct M S.moves (q j) (F j) x|
  let I (j : ℕ) := if |M.mass x-r (s j)| ≤ η then B else 0
  have hI : (∑ j ∈ Finset.range K, I j) ≤ stripBound n t η * B := by
    simp only [I,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (stripVisits_card_le n ht hη' (M.mass x)) hB
  have hD : (∑ j ∈ Finset.range K, D j) ≤
      (2 ^ S.moves.length - 1) * (2*B) * stripBound n t η :=
    summed_refresh_change M S.moves S.markov_moves n ht hη' _ q hv₁ hq hm hb x
  have hp (j) (hj : j < K) : |G (v j) - z j| ≤ B * (1/N) + D j + I j := by
    have he : U (s (j+1)) = F j := by simp [F,min_eq_left (Nat.succ_le_of_lt hj)]
    have hl : |v j - s (j+1)| ≤ 1/N := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hv j hj).1.2.le)]
      exact (sub_le_sub_left (hv j hj).1.1.le _).trans_eq (familyGrid_step n j)
    have hd (y) : |U (v j) y - F j y| ≤ B*(1/N) := by
      rw [← he]
      exact (h.lip _ (hv' j hj) _ (familyGrid_mem ht hj) y).trans
        (mul_le_mul_of_nonneg_left hl hB)
    unfold G z supportedStep
    rw [he]
    apply (cell_cut (hv₁ j hj) (abs_refreshProduct_le M S.moves S.markov_moves _
      (h.bound _ (hv' j hj))) (abs_refreshProduct_le M S.moves S.markov_moves _ (hb j)) x).trans
    refine add_le_add ((abs_sub_le _ (refreshProduct M S.moves (r (v j)) (F j) x) _).trans
      (add_le_add ?_ le_rfl)) le_rfl
    exact refresh_uniform S (h.meas _ (hv' j hj)) (hm j) (h.bound _ (hv' j hj)) (hb j) hd _ x
  refine (Finset.sum_le_sum (s := Finset.range K) fun j hj => ((hv j (Finset.mem_range.mp hj)).2.trans
    (mul_le_mul_of_nonneg_left (hp j (Finset.mem_range.mp hj)) (by positivity)))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  have hk : (K:ℝ) ≤ N*t := Nat.floor_le (mul_nonneg hN.le ht)
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ B*(1/N))) hD) hI) (by positivity : 0 ≤ 1/N)).trans_eq
  have hr : 0 < r t := Real.exp_pos _
  unfold stripBound
  unfold N at *
  field_simp
  ring

end ParticleReview
