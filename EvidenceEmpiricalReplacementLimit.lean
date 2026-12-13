module

public import EvidenceEmpiricalTransition
public import EvidenceTransitionQuadrature
public import EvidenceCompactQuadrature

/-! # Finite-step empirical replacement on compact seed sets

One initial cloud is reused at every step. A compact bound on the seed
controls every move probability, while the holding term stays at the seed.
The error events below use outer measure, so even an uncountable set of
seeds requires no measurable choice.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d n : ℕ}

/-- Uniform in every anchor cloud and every cut, including empty cuts. -/
theorem empiricalMoveProb_compact_bound (M : Model d) {K : Set (Point d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (X : Label n → Point d) (a : ℝ) (x : Point d),
      x ∈ K → ∀ i, empiricalMoveProb M X a x i ≤ C / population n := by
  let Q := (M.toSamplerData.proposalDensityBound : ℝ)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hc : Continuous (fun x => Q / M.p x) :=
    continuous_const.div M.p_smooth.continuous (fun x => (M.p_pos x).ne')
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro n X a x hx i
  have hN : 0 < population n := by unfold population; positivity
  refine (div_le_self (empiricalMoveWeight_nonneg M X a x i) (le_max_left _ _)).trans ?_
  unfold empiricalMoveWeight
  split
  · apply div_le_div_of_nonneg_right _ hN.le
    have hm : Q / M.p x ≤ C := (le_abs_self _).trans (hC x hx)
    exact (div_le_div₀ hQ (M.toSamplerData.proposalDensity_le _) (M.p_pos x)
      (le_max_left ..)).trans (hm.trans (le_max_right ..))
  · exact div_nonneg (zero_le_one.trans (le_max_left ..)) hN.le

/-- For any prescribed positive tolerance a deterministic compact set
captures all but that fraction of the initial anchors with high probability. -/
theorem empirical_anchor_tail (M : Model d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Set (Point d), IsCompact S ∧ Tendsto (fun n => runLaw M.toSamplerData n
      {ω | δ ≤ liveMean M.toSamplerData n ω 0 (Sᶜ.indicator 1)}) atTop (𝓝 0) := by
  obtain ⟨S, _, hS, ht⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top M.prior _) (ENNReal.ofReal_pos.mpr (half_pos hδ)).ne'
  have hμ : M.prior.real Sᶜ < δ/2 := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (half_pos hδ).le]
    apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
    simpa only [compl_eq_univ_sdiff] using ht
  have hm : Measurable (Sᶜ.indicator (1 : Point d → ℝ)) :=
    measurable_one.indicator hS.measurableSet.compl
  have hi : Integrable (Sᶜ.indicator (1 : Point d → ℝ)) M.prior :=
    (integrable_const _).indicator hS.measurableSet.compl
  have h := initial_liveMean_lln M.toSamplerData hm hi (half_pos hδ)
  refine ⟨S,hS,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => measure_mono ?_)⟩
  intro ω hω
  change δ ≤ liveMean M.toSamplerData n ω 0 (Sᶜ.indicator 1) at hω
  change δ/2 ≤ |liveMean M.toSamplerData n ω 0 (Sᶜ.indicator 1) -
    ∫ x, Sᶜ.indicator (1 : Point d → ℝ) x ∂M.prior|
  rw [integral_indicator_one hS.measurableSet.compl]
  exact le_trans (by linarith) (le_abs_self _)

/-- The two input tests here can depend on all the anchors. This is a
deterministic comparison for a single empirical transition. -/
theorem abs_empiricalAttemptTest_sub_le_local (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (a : ℝ) (x : Point d)
    {S : Set (Point d)} {f g : Point d → ℝ} {B C η : ℝ}
    (hm : ∀ i, empiricalMoveProb M ω.1 a x i ≤ C / population n)
    (hb : ∀ y, |f y - g y| ≤ B) (hx : |f x - g x| ≤ η)
    (hs : ∀ y ∈ S, |f y - g y| ≤ η) :
    |empiricalAttemptTest M ω.1 a f x - empiricalAttemptTest M ω.1 a g x| ≤
      η + C*B*liveMean M.toSamplerData n ω 0 (Sᶜ.indicator 1) := by
  let p := empiricalMoveProb M ω.1 a x
  let u := Sᶜ.indicator (1 : Point d → ℝ)
  have hp (i) : 0 ≤ p i := empiricalMoveProb_nonneg M ω.1 a x i
  have hr : 0 ≤ 1 - ∑ i, p i := sub_nonneg.mpr (sum_empiricalMoveProb_le_one M ω.1 a x)
  have hη := (abs_nonneg _).trans hx
  have hi (i) : |p i * f (ω.1 i) - p i * g (ω.1 i)| ≤
      p i * η + C*B / population n * u (ω.1 i) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp i)]
    by_cases hy : ω.1 i ∈ S
    · simpa [u,hy] using mul_le_mul_of_nonneg_left (hs _ hy) (hp i)
    · have h := mul_le_mul (hm i) (hb (ω.1 i)) (abs_nonneg _) ((hp i).trans (hm i))
      rw [div_mul_eq_mul_div] at h
      simpa [u,hy] using h.trans (le_add_of_nonneg_left (mul_nonneg (hp i) hη))
  unfold empiricalAttemptTest
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← mul_sub]
  apply (abs_add_le ..).trans
  refine (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hi i))
    (show |(1 - ∑ i, p i)*(f x-g x)| ≤ (1 - ∑ i, p i)*η by
      rw [abs_mul, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left hx hr)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  change (∑ i, p i) * η + C*B/population n * (∑ i, u (ω.1 i)) + (1-∑ i, p i)*η =
    η + C*B*((∑ i, u (ω.1 i))/population n)
  ring

/-- Lift compact convergence on deterministic bounded Borel tests to any fixed
number of attempts. Each row may have its own deterministic cut parameter. -/
theorem empiricalAttemptTest_iterate_compact_of_one_step (M : Model d)
    {a : ℝ} {b : ℕ → ℝ}
    (hstep : ∀ {K : Set (Point d)}, IsCompact K → ∀ {g : Point d → ℝ}, Measurable g →
      ∀ {B : ℝ}, (∀ y, |g y| ≤ B) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ x ∈ K,
        ε ≤ |empiricalAttemptTest M ω.1 (b n) g x - attemptTest M a g x|}) atTop (𝓝 0))
    (k : ℕ) {K : Set (Point d)} (hK : IsCompact K) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ x ∈ K,
      ε ≤ |((empiricalAttemptTest M ω.1 (b n))^[k] f) x -
        ((attemptTest M a)^[k] f) x|}) atTop (𝓝 0) := by
  induction k generalizing K ε with
  | zero => simp [not_le.mpr hε]
  | succ k ih =>
    obtain ⟨C,hC,hmove⟩ := empiricalMoveProb_compact_bound M hK
    have hB := (abs_nonneg _).trans (hb 0)
    let η := ε/3
    have hη : 0 < η := by unfold η; positivity
    let D := B+B+1
    have hD : 0 < D := by unfold D; positivity
    let δ := η/(C*D)
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨S,hS,htail⟩ := empirical_anchor_tail M hδ
    have hprev := ih (hK.union hS) η hη
    have hg := measurable_iterate_attemptTest M a k hf
    have hgb := abs_iterate_attemptTest_le M a k hb
    have hcur := hstep hK hg hgb η hη
    have ht := (htail.add hprev).add hcur
    rw [zero_add, zero_add] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    intro n
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
    rintro ω ⟨x,hx,hbad⟩
    by_contra h
    let F := (empiricalAttemptTest M ω.1 (b n))^[k] f
    let G := (attemptTest M a)^[k] f
    have hp (y) (hy : y ∈ K ∪ S) : |F y - G y| < η :=
      lt_of_not_ge fun hy' => h (Or.inl (Or.inr ⟨y,hy,hy'⟩))
    have hc : |empiricalAttemptTest M ω.1 (b n) G x - attemptTest M a G x| < η :=
      lt_of_not_ge fun he => h (Or.inr ⟨x,hx,he⟩)
    have hd : liveMean M.toSamplerData n ω 0 (Sᶜ.indicator 1) < δ :=
      lt_of_not_ge fun he => h (Or.inl (Or.inl he))
    have hh : C*D*liveMean M.toSamplerData n ω 0 (Sᶜ.indicator 1) < η :=
      (lt_div_iff₀' (mul_pos hC hD)).mp hd
    have hfb (m : ℕ) (z : Point d) : |((empiricalAttemptTest M ω.1 (b n))^[m] f) z| ≤ B := by
      induction m generalizing z with
      | zero => exact hb z
      | succ m ih' =>
        rw [Function.iterate_succ_apply']
        exact abs_empiricalAttemptTest_le M ω.1 (b n) ih' z
    have hdiff (y) : |F y - G y| ≤ D :=
      (abs_sub ..).trans ((add_le_add (hfb k y) (hgb y)).trans (le_add_of_nonneg_right zero_le_one))
    have hloc := abs_empiricalAttemptTest_sub_le_local M n ω (b n) x (hmove n _ _ x hx)
      hdiff (hp x (Or.inl hx)).le (S := S) (fun y hy => (hp y (Or.inr hy)).le)
    simp only [Function.iterate_succ_apply'] at hbad
    apply (not_lt_of_ge hbad)
    refine (abs_sub_le _ (empiricalAttemptTest M ω.1 (b n) G x) _).trans_lt ?_
    exact (add_lt_add (hloc.trans_lt (add_lt_add_right hh η)) hc).trans_eq (by unfold η; ring)

/-- Finite-T empirical replacement at deterministic moving masses. The
convergence is uniform on each compact set of seeds, even if the selected
seed depends on the initial cloud. The terminal test is deterministic. -/
theorem empiricalReplacementTest_compact_consistent_varying (M : Model d)
    {a : ℝ} (ha : a ∈ Icc 0 1) {b : ℕ → ℝ} (hbmem : ∀ n, b n ∈ Icc 0 1)
    (hlim : Tendsto b atTop (𝓝 a)) {K : Set (Point d)} (hK : IsCompact K)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ x ∈ K,
      ε ≤ |empiricalReplacementTest M ω.1 (b n) f x - replacementTest M a f x|})
      atTop (𝓝 0) := by
  apply empiricalAttemptTest_iterate_compact_of_one_step M (a := a) (b := b)
    _ M.T hK hf hb ε hε
  intro L hL g hg C hC t ht
  exact empiricalAttemptTest_compact_consistent_varying M ha hbmem hlim hL hg hC t ht

/-- The fixed-mass specialization includes the two endpoint cuts. -/
theorem empiricalReplacementTest_compact_consistent (M : Model d)
    {a : ℝ} (ha : a ∈ Icc 0 1) {K : Set (Point d)} (hK : IsCompact K)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ x ∈ K,
      ε ≤ |empiricalReplacementTest M ω.1 a f x - replacementTest M a f x|})
      atTop (𝓝 0) :=
  empiricalReplacementTest_compact_consistent_varying M ha (fun _ => ha)
    tendsto_const_nhds hK hf hb ε hε

end NestedSampling
