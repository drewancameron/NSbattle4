module

public import EvidenceRecordedKernelIntegral
public import EvidenceRecordedBirthVariance
public import EvidenceResponseTimeMesh
public import EvidenceGridCutStrip
public import EvidenceVaryingCutAverage

/-! # Variance on the original anchors admitted by a fitted cut

The empirical mean divides by the number of admitted anchors. Each positive
deterministic target mass has asymptotically positive empirical mass. The
zero convention for an empty cut is included in the finite-row bounds.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace NestedSampling
variable {d n : ℕ}

def anchorCutMean (M : Model d) (X : Label n → Point d) (a : ℝ) (f : Point d → ℝ) : ℝ :=
  recordedCutAverage M X a f / recordedCutAverage M X a (fun _ => 1)

def anchorCutVariance (M : Model d) (X : Label n → Point d) (a : ℝ) (f : Point d → ℝ) : ℝ :=
  testCov (anchorCutMean M X a) f f

private theorem anchorCutMean_eq (M : Model d) (X : Label n → Point d) (a : ℝ) (f : Point d → ℝ) :
    let S := Finset.univ.filter (fun i => recordedPotentialCut (M.V ∘ X) a (M.V (X i)))
    anchorCutMean M X a f = (∑ i ∈ S, f (X i)) / S.card := by
  intro S
  unfold anchorCutMean recordedCutAverage
  rw [div_div_div_cancel_right₀ (by unfold population; positivity : population n ≠ 0)]
  simp [S, Finset.sum_filter, Finset.sum_boole]

theorem abs_anchorCutMean_le (M : Model d) (X : Label n → Point d) (a : ℝ)
    {f : Point d → ℝ} {B : ℝ} (hf : ∀ i, |f (X i)| ≤ B) : |anchorCutMean M X a f| ≤ B := by
  rw [anchorCutMean_eq]
  let S := Finset.univ.filter (fun i => recordedPotentialCut (M.V ∘ X) a (M.V (X i)))
  change |(∑ i ∈ S, f (X i)) / (S.card : ℝ)| ≤ B
  rcases S.eq_empty_or_nonempty with h | h
  · simpa only [h, Finset.sum_empty, zero_div, abs_zero] using (abs_nonneg _).trans (hf 0)
  · rw [abs_div, abs_of_pos (by exact_mod_cast h.card_pos : (0:ℝ)<S.card),
      div_le_iff₀ (by exact_mod_cast h.card_pos)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hf i)).trans_eq
      (by simp [mul_comm]))

theorem anchorCutMean_sub (M : Model d) (X : Label n → Point d) (a : ℝ) (f g : Point d → ℝ) :
    anchorCutMean M X a (fun x => f x - g x) = anchorCutMean M X a f - anchorCutMean M X a g := by
  simp only [anchorCutMean_eq, Finset.sum_sub_distrib, sub_div]

theorem anchorCutVariance_nonneg (M : Model d) (X : Label n → Point d) (a : ℝ)
    (f : Point d → ℝ) : 0 ≤ anchorCutVariance M X a f := by
  rw [anchorCutVariance, testCov, sub_nonneg, anchorCutMean_eq, anchorCutMean_eq]
  let S := Finset.univ.filter fun i => recordedPotentialCut (M.V ∘ X) a (M.V (X i))
  change (∑ i ∈ S, f (X i))/(S.card:ℝ)*((∑ i ∈ S, f (X i))/(S.card:ℝ)) ≤
    (∑ i ∈ S, f (X i)*f (X i))/(S.card:ℝ)
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  · have hc : (0:ℝ)<S.card := by exact_mod_cast h.card_pos
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hc, div_mul_eq_mul_div, div_le_iff₀ hc]
    simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq S (fun i => f (X i)) (fun _ => (1:ℝ))

theorem abs_anchorCutVariance_le (M : Model d) (X : Label n → Point d) (a : ℝ)
    {f : Point d → ℝ} {B : ℝ} (bf : ∀ i, |f (X i)| ≤ B) :
    |anchorCutVariance M X a f| ≤ 2*B^2 := by
  unfold anchorCutVariance testCov
  have bff (i) : |f (X i)*f (X i)| ≤ B*B := by
    rw [abs_mul]; exact mul_self_le_mul_self (abs_nonneg _) (bf i)
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  exact (add_le_add (abs_anchorCutMean_le M X a bff)
    (mul_self_le_mul_self (abs_nonneg _) (abs_anchorCutMean_le M X a bf))).trans_eq (by ring)

theorem abs_anchorCutVariance_sub_le (M : Model d) (X : Label n → Point d) (a : ℝ)
    {f g : Point d → ℝ} {B e : ℝ} (bf : ∀ i, |f (X i)| ≤ B) (bg : ∀ i, |g (X i)| ≤ B)
    (he : ∀ i, |f (X i)-g (X i)| ≤ e) :
    |anchorCutVariance M X a f - anchorCutVariance M X a g| ≤ 4*B*e := by
  have hB := (abs_nonneg _).trans (bf 0)
  have hsq {x y : ℝ} (hx : |x|≤B) (hy : |y|≤B) (hxy : |x-y|≤e) :
      |x*x-y*y| ≤ (B+B)*e := by
    rw [show x*x-y*y=(x+y)*(x-y) by ring,abs_mul]
    exact mul_le_mul ((abs_add_le ..).trans (add_le_add hx hy)) hxy (abs_nonneg _) (by positivity)
  have hsub := abs_anchorCutMean_le M X a (f := fun x => f x - g x) he
  rw [anchorCutMean_sub] at hsub
  have hsum := abs_anchorCutMean_le M X a (f := fun x => f x*f x-g x*g x) (fun i => hsq (bf i) (bg i) (he i))
  rw [anchorCutMean_sub] at hsum
  unfold anchorCutVariance testCov
  rw [sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add hsum (hsq (abs_anchorCutMean_le M X a bf)
    (abs_anchorCutMean_le M X a bg) hsub)).trans_eq (by ring))

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_anchorAverage (M : Model d) {X : Ω → Label n → Point d}
    {a : Ω → ℝ} {f : Ω → Point d → ℝ}
    (hX : Measurable X) (ha : Measurable a) (hf : ∀ i, Measurable (fun w => f w (X w i))) :
    Measurable (fun w => recordedCutAverage M (X w) (a w) (f w)) := by
  unfold recordedCutAverage
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro i _
  have hz : Measurable (fun w => M.V ∘ X w) := Measurable.of_eval fun j =>
    M.V_smooth.continuous.measurable.comp (hX.eval (a := j))
  exact (hf i).ite (measurableSet_recordedPotentialCut hz ha
    (M.V_smooth.continuous.measurable.comp (hX.eval (a := i)))) measurable_const

theorem measurable_anchorCutVariance (M : Model d) {X : Ω → Label n → Point d}
    {a : Ω → ℝ} {f : Ω → Point d → ℝ}
    (hX : Measurable X) (ha : Measurable a) (hf : ∀ i, Measurable (fun w => f w (X w i))) :
    Measurable (fun w => anchorCutVariance M (X w) (a w) (f w)) := by
  have h1 := measurable_anchorAverage M (f := fun _ _ => 1) hX ha (fun _ => measurable_const)
  have hm := (measurable_anchorAverage M hX ha hf).div h1
  exact ((measurable_anchorAverage M (f := fun w x => f w x * f w x) hX ha
    (fun i => (hf i).mul (hf i))).div h1).sub (hm.mul hm)

theorem continuous_pair_row {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    (μ : (n : ℕ) → Measure (E n)) {X Y : (n : ℕ) → E n → ℝ} {x y : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousAt g (x,y))
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {w | ε ≤ |X n w-x|}) atTop (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {w | ε ≤ |Y n w-y|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => μ n {w | ε ≤ |g (X n w, Y n w)-g (x,y)|}) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hg ε hε
  have h := (hX δ hδ).add (hY δ hδ)
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro w hw
  by_contra hn
  simp only [mem_union,mem_ofPred_eq,not_or,not_le] at hn
  change ε ≤ |g (X n w, Y n w) - g (x,y)| at hw
  apply (not_lt_of_ge hw)
  simpa only [Real.dist_eq] using (hd (x := (X n w,Y n w)) (by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]; exact max_lt hn.1 hn.2))

theorem anchorCutMean_consistent (M : Model d) {a : ℝ} {b : ℕ → ℝ}
    (ha : a ∈ Ioc 0 1) (hb : ∀ n, b n ∈ Icc 0 1) (hba : Tendsto b atTop (𝓝 a))
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (bf : ∀ x, |f x| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |anchorCutMean M ω.1 (b n) f -
      massCutMean M a f|}) atTop (𝓝 0) := by
  have h1 := recordedCutAverage_consistent_of_tendsto M ⟨ha.1.le,ha.2⟩ hb hba
    (g := fun _ => (1:ℝ)) measurable_const (fun _ => (abs_of_nonneg zero_le_one).le)
  have hi : (∫ x, cutTest M a (fun _ => 1) x ∂M.prior) = a := by
    change (∫ x, {y | M.mass y < a}.indicator (fun _ => (1:ℝ)) x ∂_) = a
    rw [integral_indicator (measurableSet_lt M.measurable_mass measurable_const), setIntegral_const, smul_eq_mul, mul_one]
    exact prior_mass_cut M ⟨ha.1.le,ha.2⟩
  rw [hi] at h1
  exact continuous_pair_row (runLaw M.toSamplerData) (g := fun p => p.1 / p.2)
    (continuousAt_fst.div continuousAt_snd ha.1.ne')
    (recordedCutAverage_consistent_of_tendsto M ⟨ha.1.le,ha.2⟩ hb hba hf bf) h1 ε hε

theorem anchorCutVariance_consistent (M : Model d) {a : ℝ} {b : ℕ → ℝ}
    (ha : a ∈ Ioc 0 1) (hb : ∀ n, b n ∈ Icc 0 1) (hba : Tendsto b atTop (𝓝 a))
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (bf : ∀ x, |f x| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |anchorCutVariance M ω.1 (b n) f -
      testCov (massCutMean M a) f f|}) atTop (𝓝 0) := by
  have bsq x : |f x*f x| ≤ B*B := by
    rw [abs_mul]; exact mul_self_le_mul_self (abs_nonneg _) (bf x)
  exact continuous_pair_row (runLaw M.toSamplerData) (g := fun p => p.1 - p.2*p.2)
    (by fun_prop) (anchorCutMean_consistent M ha hb hba (hf.mul hf) bsq)
    (anchorCutMean_consistent M ha hb hba hf bf) ε hε


private theorem inverse_population_zero :
    Tendsto (fun n => 1/population n) atTop (𝓝 0) :=
  Filter.Tendsto.const_div_atTop
    (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop) _

/-- The oracle finite grid functional uses the initial anchors for the initial
variance and every conditional birth variance. The terminal partial cell is omitted. -/
def anchorOracleVariance (M : Model d) (n : ℕ) (X : Label n → Point d) (H : ℝ) : ℝ :=
  let v := fun j : ℕ => anchorCutVariance M X (r ((j:ℝ)/population n))
    (evidenceResponse M ((j:ℝ)/population n) H)
  v 0 + (∑ j ∈ Finset.range (completed n H), v j) / population n

theorem integral_row_error_consistent (M : Model d) (H : ℝ)
    (Y : (n : ℕ) → ℝ → Noise M.toSamplerData n → ℝ) (V : ℝ → ℝ)
    (hm : ∀ n, Measurable (Function.uncurry (Y n))) (hv : Measurable V)
    {B : ℝ} (hb : ∀ n s, s ∈ Ioo 0 H → ∀ ω, |Y n s ω| ≤ B)
    (bv : ∀ s ∈ Ioo 0 H, |V s| ≤ B)
    (hp : ∀ s ∈ Ioo 0 H, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |Y n s ω - V s|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(∫ s in Ioo 0 H, Y n s ω) - (∫ s in Ioo 0 H, V s)|}) atTop (𝓝 0) := by
  let μ := runLaw M.toSamplerData
  let ν := volume.restrict (Ioo 0 H)
  let D n s (ω : Noise M.toSamplerData n) := |Y n s ω - V s|
  have : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Ioo]⟩
  have hd n : Measurable (Function.uncurry (D n)) :=
    continuous_abs.measurable.comp ((hm n).sub (hv.comp measurable_fst))
  have hdom n s (hs : s ∈ Ioo 0 H) ω : D n s ω ≤ B+B :=
    (abs_sub ..).trans (add_le_add (hb n s hs ω) (bv s hs))
  have hi n : Integrable (Function.uncurry (D n)) (ν.prod (μ n)) := by
    apply Integrable.of_bound (hd n).aestronglyMeasurable (B+B)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (show ∀ᵐ s ∂ν, s ∈ Ioo 0 H from ae_restrict_mem measurableSet_Ioo)] with p hp
    change ‖|Y n p.1 p.2 - V p.1|‖ ≤ _
    simpa only [Real.norm_eq_abs,abs_abs] using hdom n p.1 hp p.2
  have hlim := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n s => ∫ ω, D n s ω ∂μ n) (f := fun _ => (0:ℝ)) (fun _ => B+B)
    (fun n => (hi n).integral_prod_left.aestronglyMeasurable) (integrable_const _)
    (by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simpa using norm_integral_le_of_norm_le_const (μ := μ n) (f := D n s)
        (C := B+B) (ae_of_all _ (fun ω => by
          simpa only [Real.norm_eq_abs,D,abs_abs] using hdom n s hs ω)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact bounded_row_integral_tendsto_zero μ (fun n => D n s)
        (fun n => (hd n).comp (f := Prod.mk s) measurable_prodMk_left)
        (fun _ _ => abs_nonneg _) (fun n => hdom n s hs) (hp s hs))
  rw [integral_zero] at hlim
  have hswap : Tendsto (fun n => ∫ ω, ∫ s, D n s ω ∂ν ∂μ n) atTop (𝓝 0) :=
    hlim.congr (fun n => integral_integral_swap (hi n))
  have h := hswap.div_const ε
  rw [zero_div] at h
  apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => ENNReal.toReal_nonneg)
  intro n
  apply (le_div_iff₀' hε).mpr
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω =>
    integral_nonneg (fun s => abs_nonneg (Y n s ω - V s))) (hi n).integral_prod_right ε)
  apply mul_le_mul_of_nonneg_left _ hε.le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  have hyi : Integrable (fun s => Y n s ω) ν := .of_bound
    ((hm n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => hb n s hs ω)
  have hvi : Integrable V ν := .of_bound hv.aestronglyMeasurable B
    ((ae_restrict_mem measurableSet_Ioo).mono bv)
  change ε ≤ |(∫ s, Y n s ω ∂ν) - ∫ s, V s ∂ν| at hω
  rw [← integral_sub hyi hvi] at hω
  exact hω.trans abs_integral_le_integral_abs


/-- Consistency of the finite trimmed-anchor variance when supplied the exact
response on its event grid, including H = 0. -/
theorem anchorOracleVariance_consistent {m l : ℕ} (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |anchorOracleVariance M n ω.1 H -
      limitCov M F H .evidence H .evidence|}) atTop (𝓝 0) := by
  let G := fun s : ℝ => evidenceResponse M (max 0 (min s H)) H
  obtain ⟨hG,B,bG⟩ := boundedBorel_evidenceResponse M
    (s := fun s : ℝ => max 0 (min s H)) (measurable_const.max (measurable_id.min measurable_const))
    (fun _ => le_max_left ..) (fun s => max_le hH (min_le_right s H))
  change Measurable (Function.uncurry G) at hG
  change ∀ p : ℝ × Point d, |G p.1 p.2| ≤ B at bG
  have hB := (abs_nonneg _).trans (bG (0,0))
  have hkey s (hs : s ∈ Icc 0 H) : G s = evidenceResponse M s H := by
    simp [G,min_eq_left hs.2,max_eq_right hs.1]
  let u n (j : ℕ) := (j:ℝ)/population n
  let v n (ω : Noise M.toSamplerData n) j := anchorCutVariance M ω.1 (r (u n j)) (G (u n j))
  let y n (s : ℝ) (ω : Noise M.toSamplerData n) :=
    if completed n s < completed n H then v n ω (completed n s) else 0
  let Z s := testCov (fluidLiveMean M s) (G s) (G s)
  have um (n) : Monotone (u n) := fun _ _ h => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr h) (by unfold population; positivity)
  have up n j : 0 ≤ u n j := div_nonneg (Nat.cast_nonneg _) (by unfold population; positivity)
  have bz s (hs : 0 ≤ s) : |Z s| ≤ 2*B^2 := by
    have ha : r s ∈ Ioc 0 1 := ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
    have h1 := abs_massCutMean_le M ha (fun x => bG (s,x))
    have h2 := abs_massCutMean_le M ha (f := fun x => G s x*G s x) (fun x => by
      rw [abs_mul]; exact mul_self_le_mul_self (abs_nonneg _) (bG (s,x)))
    unfold Z testCov
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    exact (add_le_add h2 (mul_self_le_mul_self (abs_nonneg _) h1)).trans_eq (by ring)
  have hy n : Measurable (Function.uncurry (y n)) := by
    have hj : Measurable (fun s : ℝ => completed n s) := (measurable_const.mul measurable_id).nat_floor
    have hmj (j) : Measurable (fun ω : Noise M.toSamplerData n => if j < completed n H then v n ω j else 0) := by
      split_ifs
      · exact measurable_anchorCutVariance M measurable_fst measurable_const
          (fun i => hG.comp (measurable_const.prodMk (measurable_fst.eval (a := i))))
      · exact measurable_const
    have hv : Measurable (fun p : Noise M.toSamplerData n × ℕ =>
        if p.2 < completed n H then v n p.1 p.2 else 0) :=
      measurable_from_prod_countable_left hmj
    exact hv.comp (measurable_snd.prodMk (hj.comp measurable_fst))
  have hz : Measurable Z := by
    have hr : Measurable r := Real.measurable_exp.comp measurable_id.neg
    have h := measurable_massCutMean M hr hG
    exact (measurable_massCutMean M hr (F := fun s x => G s x*G s x) (hG.mul hG)).sub (h.mul h)
  have by' n s ω : |y n s ω| ≤ 2*B^2 := by
    unfold y
    split_ifs
    · exact abs_anchorCutVariance_le M _ _ (fun i => bG (_,ω.1 i))
    · rw [abs_zero]; positivity
  have hypo s (hs : s ∈ Ioo 0 H) (c : ℝ) (hc : 0<c) :
      Tendsto (fun n => runLaw M.toSamplerData n {ω | c ≤ |y n s ω - Z s|}) atTop (𝓝 0) := by
    let t n := u n (completed n s)
    have ha : r s ∈ Ioc 0 1 := ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)⟩
    have hb n : r (t n) ∈ Icc 0 1 :=
      ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (up n _))⟩
    have hl : Tendsto (fun n => r (t n)) atTop (𝓝 (r s)) := by
      refine Metric.tendsto_nhds.mpr fun e he => ?_
      filter_upwards [inverse_population_zero.eventually_lt_const he] with n hn
      exact (evidence_grid_mass_bounds n hs.1.le).trans_lt hn
    have hprob := anchorCutVariance_consistent M ha hb hl
      (hG.comp (measurable_const.prodMk measurable_id)) (fun x => bG (s,x)) _ (half_pos hc)
    have hk : ∀ᶠ n : ℕ in atTop, completed n s < completed n H := by
      filter_upwards [inverse_population_zero.eventually_lt_const (sub_pos.mpr hs.2)] with n hn
      by_contra! h
      have hu := (um n h).trans (evidence_grid_time_bounds n hs.1.le).1
      have hv := (evidence_grid_time_bounds n hH).2
      rw [add_div] at hv
      change u n (completed n H) ≤ s at hu
      dsimp only [u] at hu
      linarith
    have he := inverse_population_zero.const_mul (4*B*(2+H))
    rw [mul_zero] at he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hk, he.eventually_lt_const (half_pos hc)] with n hn hn'
    apply measure_mono
    intro ω hω
    change c ≤ |(if completed n s < completed n H then v n ω (completed n s) else 0) - Z s| at hω
    rw [ite_eq_left hn] at hω
    have ht := (evidence_grid_time_bounds n hs.1.le).1
    have hr := (evidence_grid_time_bounds n hs.1.le).2
    rw [add_div] at hr
    have hdiff : s - t n ≤ 1/population n := by dsimp only [t,u]; linarith
    have bd := abs_anchorCutVariance_sub_le M ω.1 (r (t n)) (f := G (t n)) (g := G s)
      (fun i => bG (_,ω.1 i)) (fun i => bG (_,ω.1 i)) (fun i => by
        rw [hkey _ ⟨up n _,ht.trans hs.2.le⟩, hkey _ (Ioo_subset_Icc_self hs)]
        exact (abs_evidenceResponse_start_sub_le M (up n _) ht hs.2.le _).trans
          (mul_le_mul_of_nonneg_left hdiff (by positivity)))
    have bd' : (4*B) * ((2+H) * (1/population n)) < c/2 := by simpa only [mul_assoc] using hn'
    change c/2 ≤ |anchorCutVariance M ω.1 (r (t n)) (G s) - Z s|
    by_contra! h
    exact (not_lt_of_ge hω) ((abs_sub_le _ (anchorCutVariance M ω.1 (r (t n)) (G s)) _).trans_lt
      ((add_lt_add (bd.trans_lt bd') h).trans_eq (add_halves c)))
  have hsum := integral_row_error_consistent M H y Z hy hz
    (fun n s _ ω => by' n s ω) (fun s hs => bz s hs.1.le) hypo
  have heq (n) (ω : Noise M.toSamplerData n) :
      (∫ s in Ioo 0 H, y n s ω) = (∑ j ∈ Finset.range (completed n H), v n ω j)/population n := by
    have h := integral_completed_step n (fun j => if j<completed n H then v n ω j else 0) hH
    rw [intervalIntegral.integral_of_le hH,integral_Ioc_eq_integral_Ioo] at h
    have he : (∑ j ∈ Finset.range (completed n H), if j < completed n H then v n ω j else 0) =
        ∑ j ∈ Finset.range (completed n H), v n ω j :=
      Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
    simpa only [y, he, lt_irrefl, ite_false,mul_zero,add_zero] using h
  have h0 := anchorCutVariance_consistent M (a := (1:ℝ)) (b := fun _ => (1:ℝ))
    (by simp) (fun _ => by simp) tendsto_const_nhds
    (hG.comp (measurable_const.prodMk measurable_id)) (fun x => bG (0,x))
  have htarget : limitCov M F H .evidence H .evidence =
      testCov (massCutMean M 1) (G 0) (G 0) + ∫ s in Ioo 0 H, Z s := by
    rw [limitCov_evidence_eq_response M F hH hH,min_self,hkey 0 ⟨le_rfl,hH⟩]
    have hm : massCutMean M 1 = (fun f => ∫ x, f x ∂M.prior) := funext (massCutMean_one M)
    rw [hm]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo (fun s hs => by
      simp only [Z,hkey _ (Ioo_subset_Icc_self hs)])
  have hinit n (ω : Noise M.toSamplerData n) : anchorOracleVariance M n ω.1 H =
      anchorCutVariance M ω.1 1 (G 0) + ∫ s in Ioo 0 H, y n s ω := by
    rw [heq,anchorOracleVariance]
    congr 1
    · simp [r,hkey 0 ⟨le_rfl,hH⟩]
    · congr 1
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [v]
      rw [hkey _ ⟨up n j,(um n (Nat.le_of_lt (Finset.mem_range.mp hj))).trans
        (evidence_grid_time_bounds n hH).1⟩]
  have hj := (h0 _ (half_pos hε)).add (hsum _ (half_pos hε))
  rw [add_zero] at hj
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hj (fun _ => bot_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  change ε ≤ |anchorOracleVariance M n ω.1 H - limitCov M F H .evidence H .evidence| at hω
  rw [hinit,htarget,add_sub_add_comm] at hω
  by_contra h
  simp only [mem_union,mem_ofPred_eq,not_or,not_le] at h
  exact hω.not_gt ((abs_add_le ..).trans_lt ((add_lt_add h.1 h.2).trans_eq (add_halves ε)))

end NestedSampling
