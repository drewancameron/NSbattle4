module

public import RefreshBackwardRegularity
public import RefreshSchedule
import all BackwardEquation

/-! # Integrating the backward response in its terminal time (G2T.33, G2T.51) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem backwardTerm_eq_integral (k : ℕ) (s t : ℝ)
    (f : Point d → ℝ) (x : Point d) :
    refreshBackwardTerm M S.moves t f k s x = ∫ u in timeSimplex k s t, refreshOrderedResponse M S.moves u f x := by
  cases k with
  | succ k => rfl
  | zero =>
    have he : timeSimplex 0 s t = univ := by
      ext u
      simp [timeSimplex, StrictMono]
    simp [refreshBackwardTerm, he, refreshOrderedResponse, measureReal_def, volume_pi]

/-- Slice the ordered simplex by its last coordinate. The corresponding generator
acts on the terminal test before all of the earlier generators. -/
theorem backwardTerm_succ_integral_last {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (k : ℕ) (x : Point d) :
    IntegrableOn (fun v => refreshBackwardTerm M S.moves v (refreshBackwardGenerator M S.moves v f) k s x) (Ioo s t) ∧
    refreshBackwardTerm M S.moves t f (k+1) s x =
      ∫ v in Ioo s t, refreshBackwardTerm M S.moves v (refreshBackwardGenerator M S.moves v f) k s x := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
  let F := (timeSimplex (k+1) s t).indicator (fun u => refreshOrderedResponse M S.moves u f x)
  have hi : Integrable F := (integrable_indicator_iff (measurableSet_timeSimplex _ _ _)).mpr
    ((refreshBackwardRegular_of_model M S.moves S.markov_moves t f hf bf s t hs hst le_rfl).2.2.1 k x)
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
  have hprod : Integrable (fun p => F (e.symm p)) (volume.prod volume) :=
    (hp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  have hslice (v : ℝ) : (∫ w, F (e.symm (v,w))) = (Ioo s t).indicator
      (fun v => refreshBackwardTerm M S.moves v (refreshBackwardGenerator M S.moves v f) k s x) v := by
    have helast (w) : e.symm (v,w) (Fin.last k) = v := by
      exact congrArg Prod.fst (e.apply_symm_apply (v,w))
    have heprev (w) (i : Fin k) : e.symm (v,w) i.castSucc = w i := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hmem (w) : e.symm (v,w) ∈ timeSimplex (k+1) s t ↔
        v ∈ Ioo s t ∧ w ∈ timeSimplex k s v := by
      simp only [mem_timeSimplex_last_iff, helast, heprev]
    by_cases hv : v ∈ Ioo s t
    · rw [indicator_of_mem hv, S.backwardTerm_eq_integral, ← integral_indicator (measurableSet_timeSimplex k s v)]
      apply integral_congr_ae (ae_of_all _ _)
      intro w
      by_cases hw : w ∈ timeSimplex k s v
      · dsimp only [F]
        rw [indicator_of_mem ((hmem w).mpr ⟨hv,hw⟩), indicator_of_mem hw]
        simp [refreshOrderedResponse, List.finRange_succ_last, List.foldr_map, helast, heprev]
      · simp [F, (hmem w).not.mpr (by simp [hw]), hw]
    · rw [indicator_of_notMem hv]
      simp [F, fun w => (hmem w).not.mpr (by simp [hv])]
  constructor
  · apply (integrable_indicator_iff measurableSet_Ioo).mp
    exact hprod.integral_prod_left.congr (ae_of_all _ hslice)
  · change (∫ u in timeSimplex (k+1) s t, refreshOrderedResponse M S.moves u f x) = _
    rw [← integral_indicator (measurableSet_timeSimplex _ _ _)]
    change (∫ u, F u) = _
    rw [← hp.symm.integral_comp' F]
    change (∫ p, F (e.symm p) ∂volume.prod volume) = _
    rw [integral_prod _ hprod, ← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (ae_of_all _ hslice)

/-- Forward integral equation from G2T.33, evaluated on the actual bounded
Borel representative at each physical point. -/
theorem backward_eq_add_integral_generator {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (x : Point d) :
    refreshBackward M S.moves s t f x = f x + ∫ v in s..t, refreshBackward M S.moves s v (refreshBackwardGenerator M S.moves v f) x := by
  let F (k : ℕ) (v : ℝ) := refreshBackwardTerm M S.moves v (refreshBackwardGenerator M S.moves v f) k s x
  let b (k : ℕ) := (2*C) * ((2*(t-s))^k / k.factorial)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb x)
  have hgen {v} (hv : v ∈ Ioo s t) : ∀ y, |refreshBackwardGenerator M S.moves v f y| ≤ 2*C := by
    have hr : r v ∈ Ioo (0:ℝ) 1 := ⟨Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hs.trans_lt hv.1))⟩
    exact abs_refreshBackwardGenerator_le M S.moves S.markov_moves v hb (abs_tau_le_of_unit M (surface_unit_of_model M _ hr) hb)
  have hbound (k : ℕ) (v : ℝ) (hv : v ∈ Ioo s t) : ‖F k v‖ ≤ b k := by
    apply (abs_refreshBackwardTerm_le M S.moves S.markov_moves
      hs hv.1.le (hgen hv) k x).trans
    dsimp only [b]
    gcongr
    · linarith [hv.1]
    · exact hv.2.le
  have hslice := S.backwardTerm_succ_integral_last hs hst hf ⟨C,hb⟩
  have hi (k : ℕ) : IntegrableOn (F k) (Ioo s t) := (hslice k x).1
  have hsum : Summable (fun k => ∫ v in Ioo s t, ‖F k v‖) := by
    have hbSum : Summable b := (Real.summable_pow_div_factorial _).mul_left _
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (f := fun k => volume.real (Ioo s t) * b k) _ (hbSum.mul_left _)
    intro k
    apply (setIntegral_mono_on (hi k).norm (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
      (hbound k)).trans_eq
    simp [smul_eq_mul]
  have hseries := (refreshBackwardRegular_of_model M S.moves S.markov_moves t f hf ⟨C,hb⟩ s t hs hst le_rfl).2.2.2.1 x
  rw [refreshBackward, hseries.tsum_eq_zero_add, intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
  change f x + _ = f x + _
  congr 1
  calc
    _ = ∑' k, ∫ v in Ioo s t, F k v := tsum_congr (fun k => (hslice k x).2)
    _ = _ := integral_tsum_of_summable_integral_norm hi hsum

end NestedSampling.RefreshSchedule
