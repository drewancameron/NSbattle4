module

public import ParticleAdaptiveBackwardRegularity
public import BackwardTime
public import BorelBirthBracket
import all BackwardEquation

/-! # Time regularity and terminal-time equation for the oracle response

G2T.33 and G2T.51 are applied to the full oracle evolution. Slicing at
the last coordinate puts that time's generator next to the terminal test.
The starting-time modulus instead uses the first coordinate of the simplex.
Neither calculation differentiates the covariance curve. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Filter
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d) (c C κ : ℝ)

private theorem oracleBackwardTerm_eq_integral (k : ℕ) (s t : ℝ)
    (f : Point d → ℝ) (x : Point d) :
    oracleBackwardTerm M c C κ t f k s x = ∫ u in timeSimplex k s t, oracleOrderedResponse M c C κ u f x := by
  cases k with
  | succ k => rfl
  | zero =>
    have he : timeSimplex 0 s t = univ := by
      ext u
      simp [timeSimplex, StrictMono]
    simp [oracleBackwardTerm, he, oracleOrderedResponse, measureReal_def, volume_pi]

/-- Slice the ordered simplex by its last coordinate. The corresponding generator
acts on the terminal test before all of the earlier generators. -/
theorem oracleBackwardTerm_succ_integral_last {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ L : ℝ, ∀ x, |f x| ≤ L)
    (k : ℕ) (x : Point d) :
    IntegrableOn (fun v => oracleBackwardTerm M c C κ v (oracleGenerator M c C κ v f) k s x) (Ioo s t) ∧
    oracleBackwardTerm M c C κ t f (k+1) s x =
      ∫ v in Ioo s t, oracleBackwardTerm M c C κ v (oracleGenerator M c C κ v f) k s x := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
  let F := (timeSimplex (k+1) s t).indicator (fun u => oracleOrderedResponse M c C κ u f x)
  have hi : Integrable F := (integrable_indicator_iff (measurableSet_timeSimplex _ _ _)).mpr
    ((oracleBackwardRegular_of_model M c C κ t f hf bf s t hs hst le_rfl).2.2.1 k x)
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
  have hprod : Integrable (fun p => F (e.symm p)) (volume.prod volume) :=
    (hp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  have hslice (v : ℝ) : (∫ w, F (e.symm (v,w))) = (Ioo s t).indicator
      (fun v => oracleBackwardTerm M c C κ v (oracleGenerator M c C κ v f) k s x) v := by
    have helast (w) : e.symm (v,w) (Fin.last k) = v := by
      exact congrArg Prod.fst (e.apply_symm_apply (v,w))
    have heprev (w) (i : Fin k) : e.symm (v,w) i.castSucc = w i := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hmem (w) : e.symm (v,w) ∈ timeSimplex (k+1) s t ↔
        v ∈ Ioo s t ∧ w ∈ timeSimplex k s v := by
      simp only [mem_timeSimplex_last_iff, helast, heprev]
    by_cases hv : v ∈ Ioo s t
    · rw [indicator_of_mem hv, oracleBackwardTerm_eq_integral M c C κ, ← integral_indicator (measurableSet_timeSimplex k s v)]
      apply integral_congr_ae (ae_of_all _ _)
      intro w
      by_cases hw : w ∈ timeSimplex k s v
      · dsimp only [F]
        rw [indicator_of_mem ((hmem w).mpr ⟨hv,hw⟩), indicator_of_mem hw]
        simp [oracleOrderedResponse, List.finRange_succ_last, List.foldr_map, helast, heprev]
      · simp [F, (hmem w).not.mpr (by simp [hw]), hw]
    · rw [indicator_of_notMem hv]
      simp [F, fun w => (hmem w).not.mpr (by simp [hv])]
  constructor
  · apply (integrable_indicator_iff measurableSet_Ioo).mp
    exact hprod.integral_prod_left.congr (ae_of_all _ hslice)
  · change (∫ u in timeSimplex (k+1) s t, oracleOrderedResponse M c C κ u f x) = _
    rw [← integral_indicator (measurableSet_timeSimplex _ _ _)]
    change (∫ u, F u) = _
    rw [← hp.symm.integral_comp' F]
    change (∫ p, F (e.symm p) ∂volume.prod volume) = _
    rw [integral_prod _ hprod, ← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (ae_of_all _ hslice)

/-- Forward integral equation from G2T.33, evaluated on the actual bounded
Borel representative at each physical point. -/
theorem oracleBackward_eq_add_integral_generator {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {f : Point d → ℝ} (hf : Measurable f) {L : ℝ}
    (hb : ∀ x, |f x| ≤ L) (x : Point d) :
    oracleBackward M c C κ s t f x = f x + ∫ v in s..t, oracleBackward M c C κ s v (oracleGenerator M c C κ v f) x := by
  let F (k : ℕ) (v : ℝ) := oracleBackwardTerm M c C κ v (oracleGenerator M c C κ v f) k s x
  let b (k : ℕ) := (2*L) * ((2*(t-s))^k / k.factorial)
  have hC : 0 ≤ L := (abs_nonneg _).trans (hb x)
  have hgen {v} (hv : v ∈ Ioo s t) : ∀ y, |oracleGenerator M c C κ v f y| ≤ 2*L := by
    exact (oracleGenerator_properties M c C κ v (hs.trans_lt hv.1) hf hb).2
  have hbound (k : ℕ) (v : ℝ) (hv : v ∈ Ioo s t) : ‖F k v‖ ≤ b k := by
    apply (abs_oracleBackwardTerm_le M c C κ
      hs hv.1.le (hgen hv) k x).trans
    dsimp only [b]
    gcongr
    · linarith [hv.1]
    · exact hv.2.le
  have hslice := oracleBackwardTerm_succ_integral_last M c C κ hs hst hf ⟨L,hb⟩
  have hi (k : ℕ) : IntegrableOn (F k) (Ioo s t) := (hslice k x).1
  have hsum : Summable (fun k => ∫ v in Ioo s t, ‖F k v‖) := by
    have hbSum : Summable b := (Real.summable_pow_div_factorial _).mul_left _
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (f := fun k => volume.real (Ioo s t) * b k) _ (hbSum.mul_left _)
    intro k
    apply (setIntegral_mono_on (hi k).norm (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
      (hbound k)).trans_eq
    simp [smul_eq_mul]
  have hseries := (oracleBackwardRegular_of_model M c C κ t f hf ⟨L,hb⟩ s t hs hst le_rfl).2.2.2.1 x
  rw [oracleBackward, hseries.tsum_eq_zero_add, intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
  change f x + _ = f x + _
  congr 1
  calc
    _ = ∑' k, ∫ v in Ioo s t, F k v := tsum_congr (fun k => (hslice k x).2)
    _ = _ := integral_tsum_of_summable_integral_norm hi hsum

/-- Uniform in position, the response is Lipschitz in its starting time for
each fixed terminal time. Its spatial test may be discontinuous. -/
theorem abs_oracleBackward_sub_le {t : ℝ}
    {f : Point d → ℝ} (hf : Measurable f) {L : ℝ} (hb : ∀ x, |f x| ≤ L)
    {s u : ℝ} (hs : s ∈ Icc 0 t) (hu : u ∈ Icc 0 t) (x : Point d) :
    |oracleBackward M c C κ s t f x - oracleBackward M c C κ u t f x| ≤ (2*L*Real.exp (2*t)) * |s-u| := by
  wlog hsu : s ≤ u generalizing s u
  · rw [abs_sub_comm, abs_sub_comm s u]
    exact this hu hs (le_of_not_ge hsu)
  have hC : 0 ≤ L := (abs_nonneg _).trans (hb x)
  have hreg := oracleBackwardRegular_of_model M c C κ t
  have reg {v} (hv : v ∈ Icc 0 t) := hreg f hf ⟨L,hb⟩ v t hv.1 hv.2 le_rfl
  let term (v : ℝ) (k : ℕ) := oracleBackwardTerm M c C κ t f k v x
  have hsum {v} (hv : v ∈ Icc 0 t) : Summable (term v) := (reg hv).2.2.2.1 x
  have hdiff : Summable (fun k => term s k - term u k) := (hsum hs).sub (hsum hu)
  let B (k : ℕ) := (2*L*(u-s)) * ((2*t)^k / k.factorial)
  have hB : Summable B := (Real.summable_pow_div_factorial _).mul_left _
  have hterm (k : ℕ) : |term s (k+1) - term u (k+1)| ≤ B k := by
    have hsub : timeSimplex (k+1) u t ⊆ timeSimplex (k+1) s t :=
      fun v hv => ⟨hv.1,fun i => ⟨hsu.trans_lt (hv.2 i).1,(hv.2 i).2⟩⟩
    change |(∫ v in timeSimplex (k+1) s t, oracleOrderedResponse M c C κ v f x) -
      ∫ v in timeSimplex (k+1) u t, oracleOrderedResponse M c C κ v f x| ≤ _
    rw [← setIntegral_sdiff (measurableSet_timeSimplex _ _ _) ((reg hs).2.2.1 k x) hsub]
    have hbnd := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := timeSimplex (k+1) s t \ timeSimplex (k+1) u t) (f := fun v => oracleOrderedResponse M c C κ v f x)
      ((measure_mono sdiff_subset).trans_lt (timeSimplex_volume_lt_top (k+1) s t))
      (fun v hv => abs_oracleOrderedResponse_le M c C κ hs.1 hv.1 hb x)
    apply hbnd.trans
    apply (mul_le_mul_of_nonneg_left (timeSimplex_real_volume_sdiff_le k hsu hs.2) (by positivity : 0 ≤ 2^(k+1)*L)).trans
    have hp := pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (sub_le_self t hs.1) k
    calc
      _ ≤ 2^(k+1)*L*((u-s)*(t^k/k.factorial)) := by gcongr
      _ = B k := by dsimp [B]; rw [mul_pow]; ring
  change |(∑' k, term s k) - ∑' k, term u k| ≤ _
  rw [← (hsum hs).tsum_sub (hsum hu), hdiff.tsum_eq_zero_add]
  change |(f x - f x) + _| ≤ _
  rw [sub_self, zero_add, abs_of_nonpos (sub_nonpos.mpr hsu)]
  apply (tsum_of_norm_bounded (f := fun k => term s (k+1) - term u (k+1)) hB.hasSum hterm).trans_eq
  dsimp only [B]
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  ring

/-- The ordered backward response is constant in the starting time after its
terminal time. Consequently the same test curve has a uniform modulus on a
common horizon when individual birth sums have different terminal times. -/
theorem oracleBackward_testCurve_on_horizon
    {H : ℝ} (t : ClockInterval H) (f : Point d → ℝ) (hf : Measurable f)
    (bf : ∃ L : ℝ, ∀ x, |f x| ≤ L) :
    (∀ s ∈ Icc 0 H, Measurable (oracleBackward M c C κ s t f)) ∧
    (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |oracleBackward M c C κ s t f x| ≤ B) ∧
    UniformTimeTest H (fun s => oracleBackward M c C κ s t f) := by
  have reg := oracleBackwardRegular_of_model M c C κ (t : ℝ)
  obtain ⟨B,hB⟩ := (reg f hf bf 0 t le_rfl t.2.1 le_rfl).2.1
  have hF s (hs : s ∈ Icc 0 (t:ℝ)) := (reg f hf bf s t hs.1 hs.2 le_rfl).1
  obtain ⟨L,hC⟩ := bf
  have hC0 := (abs_nonneg _).trans (hC 0)
  have hu : UniformTimeTest t (fun s => oracleBackward M c C κ s t f) :=
    uniformTimeTest_of_lipschitz (K := 2*L*Real.exp (2*t)) (by positivity)
      (fun _ hs _ hv x => abs_oracleBackward_sub_le M c C κ hf hC hs hv x)
  have he (s : ℝ) : oracleBackward M c C κ s t f = oracleBackward M c C κ (min s t) t f := by
    rcases le_total s (t : ℝ) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, oracleBackward_eq_of_le M c C κ h, oracleBackward_eq_of_le M c C κ le_rfl]
  have hmin (s : ℝ) (hs : s ∈ Icc 0 H) : min s (t:ℝ) ∈ Icc 0 (t:ℝ) :=
    ⟨le_min hs.1 t.2.1, min_le_right ..⟩
  refine ⟨fun s hs => he s ▸ hF _ (hmin s hs),
    ⟨B, fun s hs => he s ▸ hB _ (hmin s hs)⟩, ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,huδ⟩ := hu ε hε
  refine ⟨δ,hδ,fun s hs v hv hd x => ?_⟩
  change |oracleBackward M c C κ s t f x - oracleBackward M c C κ v t f x| ≤ ε
  rw [he s, he v]
  apply huδ _ (hmin s hs) _ (hmin v hv) _ x
  apply lt_of_le_of_lt _ hd
  simpa [Real.dist_eq] using abs_min_sub_min_le_max s (t:ℝ) v (t:ℝ)

/-- The terminal-time integral equation can be evaluated against any finite
physical measure. The generator is integrated on the ordered time interval. -/
theorem integral_oracleBackward_eq_add_integral_generator (μ : Measure (Point d))
    [IsFiniteMeasure μ] {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {L : ℝ} (hb : ∀ x, |f x| ≤ L) :
    let g v := oracleBackward M c C κ s v (oracleGenerator M c C κ v f)
    IntervalIntegrable (fun v => ∫ x, g v x ∂μ) volume s t ∧
    (∫ x, oracleBackward M c C κ s t f x ∂μ) = (∫ x, f x ∂μ) + ∫ v in s..t, ∫ x, g v x ∂μ := by
  intro g
  rcases eq_or_lt_of_le hst with rfl | hst'
  · simp [oracleBackward_eq_of_le M c C κ le_rfl]
  let q (v : ℝ) := if v ∈ Ioo s t then v else t
  have hq : Measurable q := Measurable.ite measurableSet_Ioo measurable_id measurable_const
  have hsq (v) : s < q v := by
    dsimp [q]
    split_ifs with h
    · exact h.1
    · exact hst'
  have hqt (v) : q v ≤ t := by
    dsimp [q]
    split_ifs with h
    · exact h.2.le
    · rfl
  have hA : Measurable (fun p : ℝ × Point d => oracleGenerator M c C κ (q p.1) f p.2) :=
    measurable_oracleGenerator_param M c C κ hq
      (fun v => hs.trans_lt (hsq v)) (f := fun _ => f) (hf.comp measurable_snd)
  have hB v := (oracleGenerator_properties M c C κ _ (hs.trans_lt (hsq v)) hf hb).2
  have hg : Measurable (fun p : ℝ × Point d => g (q p.1) p.2) :=
    measurable_oracleBackward_param M c C κ measurable_const (hq.comp measurable_fst) (fun _ => hs)
      measurable_snd (f := fun p => oracleGenerator M c C κ (q p.1) f)
      (hA.comp (measurable_fst.fst.prodMk measurable_snd))
  let mT := volume.restrict (Ioo s t)
  have hi : Integrable (fun p : ℝ × Point d => g (q p.1) p.2) (mT.prod μ) := by
    apply Integrable.of_bound hg.aestronglyMeasurable (2*L*Real.exp (2*(t-s)))
    apply ae_of_all
    intro p
    refine (abs_oracleBackward_le_exp M c C κ hs (hsq p.1).le (hB p.1) p.2).trans ?_
    have hC := (abs_nonneg _).trans (hb 0)
    gcongr
    exact hqt _
  have he : EqOn (fun v => ∫ x, g (q v) x ∂μ) (fun v => ∫ x, g v x ∂μ) (Ioo s t) :=
    fun _ hv => by simp only [q, ite_eq_left hv]
  have hi' : IntegrableOn (fun v => ∫ x, g v x ∂μ) (Ioo s t) :=
    IntegrableOn.congr_fun hi.integral_prod_left he measurableSet_Ioo
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr hi', ?_⟩
  rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo, ← setIntegral_congr_fun measurableSet_Ioo he,
    integral_integral_swap hi, ← integral_add (Integrable.of_bound hf.aestronglyMeasurable L (ae_of_all μ hb))
      hi.integral_prod_right]
  apply integral_congr_ae (ae_of_all μ _)
  intro x
  rw [oracleBackward_eq_add_integral_generator M c C κ hs hst hf hb x, intervalIntegral.integral_of_le hst,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo (fun v hv => by simp only [q, ite_eq_left hv, g])

theorem oracleBackward_measure_pair (μ ν : Measure (Point d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (E : (Point d → ℝ) → ℝ)
    (hE : ∀ {g : Point d → ℝ}, Measurable g → ∀ {B : ℝ}, (∀ x, |g x| ≤ B) →
      E g = (∫ x, g x ∂μ) - ∫ x, g x ∂ν)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : Point d → ℝ} (hf : Measurable f)
    {L : ℝ} (hb : ∀ x, |f x| ≤ L) :
    let g v := oracleBackward M c C κ s v (oracleGenerator M c C κ v f)
    IntervalIntegrable (fun v => E (g v)) volume s t ∧
    E (oracleBackward M c C κ s t f) = E f + ∫ v in s..t, E (g v) := by
  intro g
  obtain ⟨hμ,eμ⟩ := integral_oracleBackward_eq_add_integral_generator M c C κ μ hs hst hf hb
  obtain ⟨hν,eν⟩ := integral_oracleBackward_eq_add_integral_generator M c C κ ν hs hst hf hb
  have he : EqOn (fun v => E (g v)) (fun v => (∫ x, g v x ∂μ) - ∫ x, g v x ∂ν) (Ioo s t) := by
    intro v hv
    obtain ⟨ha,ba⟩ := oracleGenerator_properties M c C κ v (hs.trans_lt hv.1) hf hb
    obtain ⟨hg,bg⟩ := oracleBackward_test_measurable_bound M c C κ hs hv.1.le ha ba
    exact hE hg bg
  have hb' := oracleBackward_test_measurable_bound M c C κ hs hst hf hb
  refine ⟨(hμ.sub hν).congr_uIoo (uIoo_of_le hst ▸ he.symm), ?_⟩
  rw [hE hb'.1 hb'.2, hE hf hb, eμ, eν, intervalIntegral.integral_congr_Ioo_of_le hst he,
    intervalIntegral.integral_sub hμ hν]
  ring

end ParticleReview
