module

public import ParticleAdaptivePhysical
public import PolygonTimeModulus
import ParticleHitCenter

/-! # Physical mass interpolation and deterministic centring (G5.45)

Two times at distance at most one mesh width see either the same cutoff or
consecutive ones. The same revealed/current offset controls both kinds of
jump, including the first revealed jump and a jump at the terminal knot.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real Filter
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} {H : ℝ} (S : AdaptiveRule M)

def cutoffPolygon (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ → CutoffKind → ℝ :=
  polygon H (n+2) (fun t h => S.cutoffAt h n ω t)

theorem measurable_cutoffPolygon (H : ℝ) (n : ℕ) (t : ℝ) (h : CutoffKind) :
    Measurable (fun ω => S.cutoffPolygon H n ω t h) := by
  by_cases ht : H = 0 ∨ t = H
  · simp only [cutoffPolygon, polygon, ite_eq_left ht]
    exact S.measurable_cutoffAt h n t
  · simp only [cutoffPolygon, polygon, ite_eq_right ht]
    exact ((S.measurable_cutoffAt h n _).const_mul _).add
      ((S.measurable_cutoffAt h n _).const_mul _)

theorem cutoffAt_gap_le_offset (h : CutoffKind) (n : ℕ) (ω : Noise M.toSamplerData n)
    (u t : ClockInterval H) (hu : dist u t ≤ 1 / population n) :
    sqrt (population n) * |S.cutoffAt h n ω u - S.cutoffAt h n ω t| ≤
      S.scaledCutoffOffsetSup n H ω := by
  wlog hut : (u:ℝ) ≤ t generalizing u t
  · rw [abs_sub_comm]
    exact this t u ((dist_comm _ _).le.trans hu) (le_of_not_ge hut)
  have hN : 0 < population n := by unfold population; positivity
  have hle : completed n u ≤ completed n t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hut hN.le)
  rcases hle.eq_or_lt with he | hlt
  · cases h <;> simp [cutoffAt,he,S.scaledCutoffOffsetSup_nonneg]
  have hstep : completed n t = completed n u + 1 := by
    refine le_antisymm ?_ hlt
    unfold completed
    rw [← Nat.floor_add_one (mul_nonneg hN.le u.2.1)]
    rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hut),neg_sub,
      le_div_iff₀' hN,mul_sub] at hu
    exact Nat.floor_mono (by linarith)
  cases h with
  | current =>
    have hgap := S.scaledCutoffOffset_le_sup n ω t.2
    rw [hstep, S.revealedMass_succ] at hgap
    simpa only [cutoffAt,hstep] using hgap
  | revealed =>
    simp only [cutoffAt,hstep,S.revealedMass_succ]
    exact S.scaledCutoffOffset_le_sup n ω u.2

/-- The same measurable maximum bounds both physical polygon errors. -/
theorem cutoffPolygon_scaled_error_le (h : CutoffKind) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) :
    sqrt (population n) * |S.cutoffPolygon H n ω t h - S.cutoffAt h n ω t| ≤
      S.scaledCutoffOffsetSup n H ω := by
  have hs : 0 < sqrt (population n) := by unfold population; positivity
  rw [← le_div_iff₀' hs, ← Real.dist_eq]
  apply dist_polygon_le_of_nearby (by omega)
  intro u hu
  rw [Real.dist_eq,le_div_iff₀' hs]
  exact S.cutoffAt_gap_le_offset h n ω u t (by simpa [population] using hu)

/-- The unscaled G5.45 bound is pathwise and independent of the horizon. -/
theorem cutoffPolygon_error_le_spacing (h : CutoffKind) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) :
    |S.cutoffPolygon H n ω t h - S.cutoffAt h n ω t| ≤ initialSpacing M n ω := by
  have hs : 0 < sqrt (population n) := by unfold population; positivity
  apply (mul_le_mul_iff_right₀ hs).mp
  refine (S.cutoffPolygon_scaled_error_le h n ω t).trans ?_
  rw [S.scaledCutoffOffsetSup_eq_grid n (t.2.1.trans t.2.2)]
  apply ciSup_le
  intro j
  have hg := S.revealed_sub_current_le_initialSpacing n ω j
  rw [abs_of_nonneg hg.1]
  exact mul_le_mul_of_nonneg_left hg.2 hs.le

/-- The exact distinction between centring at the fluid mass after interpolation
and interpolating the centred fluctuation, with the actual endpoint at H. -/
theorem cutoffPolygon_original_centre (h : CutoffKind) (H : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) :
    sqrt (population n) * (S.cutoffPolygon H n ω t h - r t) =
      polygon H (n+2) (fun u j => S.scaledMass j n ω u) t h +
        sqrt (population n) * (polygon H (n+2) (fun u (_ : Unit) => r u) t () - r t) := by
  unfold cutoffPolygon scaledMass polygon
  split <;> ring

theorem massCentre_polygon_bound (n : ℕ) (t : ClockInterval H) :
    sqrt (population n) * |polygon H (n+2) (fun u (_ : Unit) => r u) t () - r t| ≤
      1 / sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have h : dist (polygon H (n+2) (fun u (_ : Unit) => r u) t ()) (r t) ≤ 1 / population n := by
    apply dist_polygon_le_of_nearby (by omega)
    intro u hu
    rw [Subtype.dist_eq,Real.dist_eq] at hu
    rw [Real.dist_eq]
    exact (r_lipschitz u.2.1 t.2.1).trans (by simpa [population] using hu)
  rw [← Real.dist_eq]
  apply (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans_eq
  have hs := sqrt_pos.mpr hN
  field_simp
  exact sq_sqrt hN.le

/-- After centring at the original fluid mass, the actual physical
interpolation error vanishes in every positive integer moment. -/
theorem cutoffPolygon_comparison (h : CutoffKind) (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    let E := fun n => supError H (fun ω t =>
      sqrt (population n) * (S.cutoffPolygon H n ω t h - r t) - S.scaledMass h n ω t)
    (∀ n, Measurable (E n)) ∧
    (∀ n, MemLp (E n) p (runLaw M.toSamplerData n) ∧
      lpNorm (E n) p (runLaw M.toSamplerData n) ≤ (log (population n + 1) + p) / sqrt (population n)) ∧
    Tendsto (fun n => lpNorm (E n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  intro E
  have hb (n ω) (t : ClockInterval H) :
      |sqrt (population n) * (S.cutoffPolygon H n ω t h - r t) - S.scaledMass h n ω t| ≤
        S.scaledCutoffOffsetSup n H ω := by
    rw [scaledMass,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact S.cutoffPolygon_scaled_error_le h n ω t
  have hm (n) : Measurable (E n) := by
    apply measurable_supError_of_right hH
    · intro t _
      exact (((S.measurable_cutoffPolygon H n t h).sub_const _).const_mul _).sub
        (S.measurable_scaledMass h n t)
    · intro ω t ht
      have hp' := continuousOn_polygon (by omega : 0 < n+2) H
        (fun s j => S.cutoffAt j n ω s) t (Ico_subset_Icc_self ht)
      have hpoly := continuousWithinAt_pi.mp (hp'.mono_of_mem_nhdsWithin
        (show Icc 0 H ∈ 𝓝[≥] t from
          mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))) h
      have hr : ContinuousWithinAt r (Ici t) t := (continuous_exp.comp continuous_id.neg).continuousWithinAt
      have hq : ContinuousWithinAt (S.cutoffAt h n ω) (Ici t) t :=
        tendsto_const_nhds.congr' ((S.eventually_cutoffAt_eq_right h n ω t).mono fun _ hu => hu.symm)
      exact (continuousWithinAt_const.mul (hpoly.sub hr)).sub
        (continuousWithinAt_const.mul (hq.sub hr))
    · exact fun ω => ⟨_,fun t ht => hb n ω ⟨t,ht⟩⟩
  have hd (n ω) : ‖E n ω‖ ≤ S.scaledCutoffOffsetSup n H ω := by
    have hn : 0 ≤ E n ω := Real.iSup_nonneg fun _ => abs_nonneg _
    rw [Real.norm_of_nonneg hn]
    exact Real.iSup_le (hb n ω) (S.scaledCutoffOffsetSup_nonneg n H ω)
  have hD (n) := S.scaledCutoffOffsetSup_moment_order n p hp hH
  have hle (n) := lpNorm_mono_real (hD n).1 (hd n)
  exact ⟨hm,fun n => ⟨(hD n).1.mono' (hm n).aestronglyMeasurable (ae_of_all _ (hd n)),
    (hle n).trans (hD n).2⟩,squeeze_zero (fun _ => lpNorm_nonneg) hle
      (S.tendsto_lpNorm_scaledCutoffOffsetSup p hp hH)⟩

end ParticleReview.AdaptiveRule
