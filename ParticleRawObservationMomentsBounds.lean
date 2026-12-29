module

public import ParticleRawObservationJumps
public import ParticleRawEvidenceProjection
import InitialObservationCLT

/-! # Adaptive supremum bounds for every observation and evidence component

The evidence estimates use the auxiliary fixed likelihood record and the
actual post-replacement live mean. No extra moment assumption is imposed
on the adaptive algorithm beyond the physical path bounds.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d m l : ℕ} {M : Model d} {H : ℝ} (A : AdaptiveRule M) (F : Tests M m l)

theorem abs_extended_le_supError (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) (i : Coord m l ⊕ EvidencePart) :
    |A.extended F n ω t i| ≤ supError H (fun ω s => A.extended F n ω s i) ω := by
  obtain ⟨B,hB⟩ := (A.finiteJumpExpansion_extended F (t.2.1.trans t.2.2) n).bounded ω
  exact le_ciSup (f := fun s : ClockInterval H => |A.extended F n ω s i|)
    ⟨B,forall_mem_range.mpr fun s => (norm_le_pi_norm _ i).trans (hB (mem_range_self s))⟩ t

theorem measurable_extended_supError (hH : 0 ≤ H) (n : ℕ) (i : Coord m l ⊕ EvidencePart) :
    Measurable (supError H (fun ω t => A.extended F n ω t i)) := by
  let X := fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) =>
    A.extended F n ω t i
  let e := fun ω (s : ℝ) => X ω (projIcc 0 H hH s)
  have he : supError H (fun ω t => A.extended F n ω t i) = supError H e := by
    funext ω
    exact iSup_congr fun t => by simp only [e,X,projIcc_of_mem _ t.2]
  rw [he]
  have hj := A.finiteJumpExpansion_extended F hH n
  apply measurable_supError_of_right hH
  · exact fun _ _ => (measurable_pi_apply i).comp (hj.measurable_value _)
  · intro ω _ _
    exact (continuousWithinAt_pi.mp (hj.cadlag ω _).1 i).comp
      continuous_projIcc.continuousWithinAt (fun _ h => monotone_projIcc hH h)
  · exact fun ω => ⟨_,fun s _ => A.abs_extended_le_supError F n ω (projIcc 0 H hH s) i⟩

/-- One bound for the three evidence parts, including the auxiliary
likelihood record's fractional birth and the exact remaining weight. -/
theorem abs_evidencePart_le (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) (i : EvidencePart) :
    let X := supError H (fun ω s => A.centeredRecord n ω s M.likelihood) ω
    let V := supError H (fun ω s => A.scaled F n ω s (.live F.likelihoodIndex)) ω
    |A.extended F n ω t (.inr i)| ≤ 2 + (1+H) * (X + V) := by
  intro X V
  let x := fun s => A.centeredRecord n ω s M.likelihood
  let v := fun s => A.scaled F n ω s (.live F.likelihoodIndex)
  have hb (y) : |M.likelihood y| ≤ 1 :=
    (abs_of_pos (M.likelihood_pos y)).trans_le (M.likelihood_le_one y)
  have hx (u : ClockInterval H) : |x u| ≤ X :=
    A.abs_recordCutValue_le_supError (fun _ : Fin 1 =>
      ⟨M.likelihood,M.toSamplerData.likelihood_measurable,⟨1,hb⟩,false⟩) n ω u 0
  have hv (u : ClockInterval H) : |v u| ≤ V :=
    A.abs_extended_le_supError F n ω u (.inl (.live F.likelihoodIndex))
  have hX := (abs_nonneg _).trans (hx t)
  have hV := (abs_nonneg _).trans (hv t)
  have hmesh : 1 / sqrt (population n) ≤ 1 := div_le_self zero_le_one (by
    rw [one_le_sqrt,population]
    linarith [Nat.cast_nonneg (α := ℝ) n])
  have hw {y s : ℝ} (hs : 0 ≤ s) : |r s * y| ≤ |y| := by
    rw [abs_mul,abs_of_pos (show 0 < r s from exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => r s * (x s - v s)) (a := 0) (b := (t:ℝ)) (C := X + V) (fun s hs => by
      rw [uIoc_of_le t.2.1] at hs
      let u : ClockInterval H := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
      exact (hw hs.1.le).trans ((abs_sub ..).trans (add_le_add (hx u) (hv u))))
  rw [sub_zero,abs_of_nonneg t.2.1] at hi
  have htotal : |A.scaled F n ω t .evidence| ≤ 1 + (X + (X + V) * H) := by
    have hp := (abs_add_le (r t * x t) (∫ s in 0..(t:ℝ), r s * (x s - v s))).trans
      (add_le_add ((hw t.2.1).trans (hx t)) (hi.trans (mul_le_mul_of_nonneg_left t.2.2
        (add_nonneg hX hV))))
    have hproj : |A.scaled F n ω t .evidence -
        (r t * x t + ∫ s in 0..(t:ℝ), r s * (x s - v s))| ≤ 1 / sqrt (population n) := by
      simp only [v,scaled,observe,centre,F.likelihood_eq]
      exact (A.evidence_projection_bound n ω t.2.1).2
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans
      (hproj.trans hmesh))).trans (add_le_add le_rfl hp)
  have hrem : |A.extended F n ω t (.inr .remainder)| ≤ 1 + V := by
    obtain ⟨h₀,h₁⟩ := A.remainder_projection_bounds F n ω t.2.1
    have h := (abs_of_nonneg h₀).trans_le (h₁.trans hmesh)
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans
      (add_le_add le_rfl ((hw t.2.1).trans (hv t)))
  have hsum : (1 + (X + (X + V) * H)) + (1 + V) = 2 + (1+H) * (X + V) := by ring
  rw [← hsum]
  have hH := t.2.1.trans t.2.2
  cases i with
  | dead =>
    rw [A.dead_fluctuation_eq_total_sub_remainder]
    exact (abs_sub ..).trans (add_le_add htotal hrem)
  | remainder => exact hrem.trans (le_add_of_nonneg_left (by positivity))
  | total => exact htotal.trans (le_add_of_nonneg_right (by positivity))

theorem evidencePart_sup_moment_order (hH : 0 ≤ H) (hrec : A.RecordCutMoments H)
    (i : EvidencePart) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n,
      let Z := supError H (fun ω t => A.extended F n ω t (.inr i))
      MemLp Z p (runLaw M.toSamplerData n) ∧ lpNorm Z p (runLaw M.toSamplerData n) ≤ C := by
  have hb (y) : |M.likelihood y| ≤ 1 :=
    (abs_of_pos (M.likelihood_pos y)).trans_le (M.likelihood_le_one y)
  obtain ⟨B,hB⟩ := hrec (fun _ : Fin 1 =>
    ⟨M.likelihood,M.toSamplerData.likelihood_measurable,⟨1,hb⟩,false⟩) 0 p hp
  obtain ⟨K,hK⟩ := A.live_sup_moment_order_borel hH hrec
    (F.continuous_base F.likelihoodIndex).measurable (F.bounded_base F.likelihoodIndex).choose_spec p hp
  refine ⟨2 + (1+H) * (B + K),?_⟩
  intro n Z
  let μ := runLaw M.toSamplerData n
  let X := supError H (fun ω s => A.centeredRecord n ω s M.likelihood)
  let V := supError H (fun ω s => A.scaled F n ω s (.live F.likelihoodIndex))
  let D := (fun _ : Noise M.toSamplerData n => (2:ℝ)) + (1+H) • (X + V)
  have hx : MemLp X p μ := (hB n).1
  have hv : MemLp V p μ := (hK n).1
  have hD : MemLp D p μ := (memLp_const _).add ((hx.add hv).const_smul _)
  have hd (ω) : ‖Z ω‖ ≤ D ω := by
    have hz : 0 ≤ Z ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    rw [Real.norm_of_nonneg hz]
    let : Nonempty (ClockInterval H) := ⟨⟨H,hH,le_rfl⟩⟩
    exact ciSup_le (fun t => A.abs_evidencePart_le F n ω t i)
  refine ⟨hD.mono' (A.measurable_extended_supError F hH n (.inr i)).aestronglyMeasurable
    (ae_of_all _ hd),(lpNorm_mono_real hD hd).trans ?_⟩
  have hp' : (1 : ENNReal) ≤ p := by exact_mod_cast hp
  refine (lpNorm_add_le (memLp_const _) hp').trans (add_le_add ?_ ?_)
  · simp [μ,hp.ne']
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ 1+H)]
    exact mul_le_mul_of_nonneg_left ((lpNorm_add_le hx hp').trans
      (add_le_add (hB n).2 (hK n).2)) (by positivity)

private theorem physical_singleton (hfloor : A.FloorMoments H) (g : PhysicalTest d)
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n,
      let Z := supError H (fun ω t => A.physicalValue (fun _ : Fin 1 => g) n ω t 0)
      MemLp Z p (runLaw M.toSamplerData n) ∧ lpNorm Z p (runLaw M.toSamplerData n) ≤ C := by
  let G := fun _ : Fin 1 => g
  obtain ⟨C,hC⟩ := hfloor.physical G p hp
  refine ⟨C,fun n => ?_⟩
  have he : supError H (fun ω t => A.physicalValue G n ω t 0) =
      fun ω => pathSup H (A.physicalValue G n ω) := by
    funext ω
    unfold supError pathSup
    refine congrArg iSup (funext fun t => ?_)
    change |A.physicalValue G n ω t 0| = ‖fun _ : Fin 1 => A.physicalValue G n ω t 0‖
    rw [pi_norm_const,Real.norm_eq_abs]
  rw [he]
  exact ⟨(hC n).1,(hC n).2.1⟩

/-- Each coordinate has every positive integer supremum moment on the closed horizon. -/
theorem extended_sup_moment_order (hH : 0 ≤ H) (hfloor : A.FloorMoments H)
    (i : Coord m l ⊕ EvidencePart) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n,
      let Z := supError H (fun ω t => A.extended F n ω t i)
      MemLp Z p (runLaw M.toSamplerData n) ∧ lpNorm Z p (runLaw M.toSamplerData n) ≤ C := by
  rcases i with c | e
  · cases c with
    | record j =>
      exact hfloor.recordCut (fun _ : Fin 1 =>
        ⟨F.record j,(F.record_measurable_bounded j).1,(F.record_measurable_bounded j).2,false⟩) 0 p hp
    | cut j =>
      simpa only [recordCutValue,RecordCutTest.test,ite_true,centeredRecord,fluidRecordMean_cutTest,
        extended,scaled,observe,centre] using hfloor.recordCut (fun _ : Fin 1 =>
          ⟨F.base j,(F.continuous_base j).measurable,F.bounded_base j,true⟩) 0 p hp
    | current => exact A.physical_singleton hfloor (.mass .current) p hp
    | revealed => exact A.physical_singleton hfloor (.mass .revealed) p hp
    | currentClock => exact A.physical_singleton hfloor (.logClock .current) p hp
    | revealedClock => exact A.physical_singleton hfloor (.logClock .revealed) p hp
    | live j =>
      exact A.live_sup_moment_order_borel hH hfloor.recordCut
        (F.continuous_base j).measurable (F.bounded_base j).choose_spec p hp
    | evidence => exact A.evidencePart_sup_moment_order F hH hfloor.recordCut .total p hp
  · exact A.evidencePart_sup_moment_order F hH hfloor.recordCut e p hp

end ParticleReview.AdaptiveRule
