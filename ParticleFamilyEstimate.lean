module

public import ParticleFamilyGram
public import ParticleFamilyLive
public import ParticleRowL2
import SimplexL2

/-! # G1. A fitted covariance from the live families at two times

The correction for the common mean uses the two observed live averages.
The maximum over a fixed finite list of marks is taken inside the row
expectation. An empty list has maximum error zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview

variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)
  {H C D : ℝ} {f g : Point d → ℝ}

/-- The moving-cut covariance for two bounded Borel marks. -/
def cutCovariance (t : ℝ) (f : Point d → ℝ) (u : ℝ) (g : Point d → ℝ) : ℝ :=
  refreshXiCov M S.moves t (cutTest M (r t) f) u (cutTest M (r u) g)

/-- The two snapshots of the seed forest give the raw Gram term.
The correction uses only the observed post-replacement live means. -/
def familyCovarianceFit (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) (u : ℝ) (g : Point d → ℝ) : ℝ :=
  markedGram S n ω t f u g -
    (1 + min t u) * (S.liveMean n ω (completed n t) f * S.liveMean n ω (completed n u) g)

/-- G1, including the version fitted with observed means. The two time
suprema include both endpoints for each mark pair, with repeats allowed. -/
def GenealogicalCovariance (H : ℝ) (F : Fin m → Point d → ℝ) : Prop :=
  UniformPairL2 M H (fun n ω t u => ⨆ ij : Fin m × Fin m,
    |markedGram S n ω t (F ij.1) u (F ij.2) - markedGramTarget S t (F ij.1) u (F ij.2)|) ∧
  UniformPairL2 M H (fun n ω t u => ⨆ ij : Fin m × Fin m,
    |familyCovarianceFit S n ω t (F ij.1) u (F ij.2) - cutCovariance S t (F ij.1) u (F ij.2)|)

theorem UniformPairL2.rowL2 {X : ∀ n, Noise M.toSamplerData n → ℝ → ℝ → ℝ}
    (h : UniformPairL2 M H X) : RowL2 M (fun n => pairSup H (X n)) := by
  obtain ⟨_,hm,hi,hl⟩ := h
  refine ⟨fun n => (memLp_two_iff_integrable_sq (hm n).aestronglyMeasurable).mpr (hi n),?_⟩
  have hr := hl.sqrt
  rw [Real.sqrt_zero] at hr
  apply hr.congr
  intro n
  rw [← lpNorm_two_sq_eq_integral_sq _ (hm n), Real.sqrt_sq lpNorm_nonneg]

/-- A fixed finite maximum commutes with the pathwise supremum. The sum of
the individual squared suprema supplies the integrable envelope. -/
theorem UniformPairL2.finite_max {ι : Type*} [Fintype ι]
    {X : ι → ∀ n, Noise M.toSamplerData n → ℝ → ℝ → ℝ}
    (h : ∀ i, UniformPairL2 M H (X i)) :
    UniformPairL2 M H (fun n ω t u => ⨆ i, |X i n ω t u|) := by
  let Y := fun n (ω : Noise M.toSamplerData n) t u => ⨆ i, |X i n ω t u|
  let A := fun i n => pairSup H (X i n)
  let B := fun n (ω : Noise M.toSamplerData n) => ⨆ i, A i n ω
  have hA i n ω : 0 ≤ A i n ω := Real.iSup_nonneg fun _ => abs_nonneg _
  have hB n ω : 0 ≤ B n ω := Real.iSup_nonneg fun i => hA i n ω
  have hY n ω t u : 0 ≤ Y n ω t u := Real.iSup_nonneg fun _ => abs_nonneg _
  have hbound (n) (ω) (z : ClockInterval H × ClockInterval H) :
      |Y n ω z.1 z.2| ≤ B n ω := by
    rw [abs_of_nonneg (hY ..)]
    apply Real.iSup_le _ (hB n ω)
    intro i
    exact (le_ciSup ((h i).1 n ω) z).trans
      (le_ciSup (Finite.bddAbove_range fun j => A j n ω) i)
  have hb n ω : BddAbove (range fun z : ClockInterval H × ClockInterval H => |Y n ω z.1 z.2|) :=
    ⟨B n ω, forall_mem_range.mpr (hbound n ω)⟩
  have he n : pairSup H (Y n) = B n := by
    funext ω
    refine le_antisymm (Real.iSup_le (hbound n ω) (hB n ω)) ?_
    have h0 : 0 ≤ pairSup H (Y n) ω := Real.iSup_nonneg fun _ => abs_nonneg _
    apply Real.iSup_le _ h0
    intro i
    apply Real.iSup_le _ h0
    intro z
    apply le_trans _ (le_ciSup (hb n ω) z)
    rw [abs_of_nonneg (hY ..)]
    exact le_ciSup (Finite.bddAbove_range fun j => |X j n ω z.1 z.2|) i
  have hm n : Measurable (pairSup H (Y n)) := by
    rw [he]
    exact Measurable.iSup fun i => (h i).2.1 n
  let W := fun n (ω : Noise M.toSamplerData n) => ∑ i, A i n ω ^ 2
  have hi n : Integrable (W n) (runLaw M.toSamplerData n) :=
    integrable_finsetSum _ fun i _ => (h i).2.2.1 n
  have hd n ω : pairSup H (Y n) ω ^ 2 ≤ W n ω := by
    rw [he]
    have hW : 0 ≤ W n ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply (Real.le_sqrt (hB n ω) hW).mp
    apply Real.iSup_le _ (Real.sqrt_nonneg _)
    intro i
    exact (Real.le_sqrt (hA i n ω) hW).mpr
      (Finset.single_le_sum (f := fun j => A j n ω ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hj n : Integrable (fun ω => pairSup H (Y n) ω ^ 2) (runLaw M.toSamplerData n) :=
    (hi n).mono_nonneg ((hm n).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (hd n))
  refine ⟨hb,hm,hj,squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => integral_mono (hj n) (hi n) (hd n)) ?_⟩
  simp only [W, A, integral_finsetSum _ (fun i _ => (h i).2.2.1 _)]
  simpa using tendsto_finsetSum Finset.univ (fun i _ => (h i).2.2.2)

theorem familyCovarianceFit_comm (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) (u : ℝ) (g : Point d → ℝ) :
    familyCovarianceFit S n ω t f u g = familyCovarianceFit S n ω u g t f := by
  unfold familyCovarianceFit
  rw [markedGram_comm S, min_comm t, mul_comm (S.liveMean n ω (completed n t) f)]

theorem cutCovariance_comm (t : ℝ) (f : Point d → ℝ) (u : ℝ) (g : Point d → ℝ) :
    cutCovariance S t f u g = cutCovariance S u g t f := refreshXiCov_comm S ..

theorem measurable_familyCovarianceFit (n : ℕ) (t u : ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => familyCovarianceFit S n ω t f u g) :=
  (measurable_markedGram S n t u hf hg).sub
    (((measurable_scheduled_liveMean S hf n _).mul (measurable_scheduled_liveMean S hg n _)).const_mul _)

theorem familyCovarianceFit_right (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) (u : ℝ) (g : Point d → ℝ) :
    ContinuousWithinAt (fun s => familyCovarianceFit S n ω s f u g) (Ici t) t := by
  have hm : Continuous (fun s => (1:ℝ) + min s u) :=
    continuous_const.add (continuous_id.min continuous_const)
  have hl : ContinuousWithinAt (fun s => S.liveMean n ω (completed n s) f) (Ici t) t :=
    tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun _ hs =>
      congrArg (fun k => S.liveMean n ω k f) hs.symm)
  exact (markedGram_right S n ω t f u g).sub
    (hm.continuousWithinAt.mul (hl.mul continuousWithinAt_const))

/-- Replacing both means costs at most a deterministic multiple of the
individual errors, uniformly over the time square. -/
theorem familyCovarianceFit_bound (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
    (n : ℕ) (ω : Noise M.toSamplerData n) {t u : ℝ} (ht : t ∈ Icc 0 H) (hu : u ∈ Icc 0 H) :
    |familyCovarianceFit S n ω t f u g - cutCovariance S t f u g| ≤
      |markedGram S n ω t f u g - markedGramTarget S t f u g| +
      (1+H) * (D * |S.liveMean n ω (completed n t) f - fluidLiveMean M t f| +
        C * |S.liveMean n ω (completed n u) g - fluidLiveMean M u g|) := by
  let x := S.liveMean n ω (completed n t) f
  let y := S.liveMean n ω (completed n u) g
  let a := fluidLiveMean M t f
  let b := fluidLiveMean M u g
  have hxy : |a*b-x*y| ≤ D * |x-a| + C * |y-b| := by
    rw [show a*b-x*y = b*(a-x) + x*(b-y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_sub_comm a, abs_sub_comm b]
    exact add_le_add (mul_le_mul_of_nonneg_right (abs_fluidLiveMean M hu.1 bg) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (abs_liveMean S bf n ω _) (abs_nonneg _))
  have hk : |1 + min t u| ≤ 1 + H := by
    rw [abs_of_nonneg (add_nonneg zero_le_one (le_min ht.1 hu.1))]
    exact add_le_add le_rfl ((min_le_left ..).trans ht.2)
  rw [show familyCovarianceFit S n ω t f u g - cutCovariance S t f u g =
    (markedGram S n ω t f u g - markedGramTarget S t f u g) + (1 + min t u) * (a*b-x*y) by
    unfold familyCovarianceFit cutCovariance markedGramTarget a b x y
    ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul hk hxy (abs_nonneg _) ((abs_nonneg _).trans hk))

theorem continuousOn_cutCovariance_of_target {u : ℝ} (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ C)
    (h : ContinuousOn (fun t => markedGramTarget S t f u g) (Icc 0 H)) :
    ContinuousOn (fun t => cutCovariance S t f u g) (Icc 0 H) := by
  have hc : Continuous (fun t => (1 + min t u) * (fluidLiveMean M t f * fluidLiveMean M u g)) :=
    (continuous_const.add (continuous_id.min continuous_const)).mul
      ((continuous_fluidLiveMean_borel M hf bf).mul continuous_const)
  simpa only [Pi.sub_def, markedGramTarget, cutCovariance, add_sub_cancel_right] using
    h.sub hc.continuousOn

private theorem error_right (n : ℕ) (ω : Noise M.toSamplerData n) {t u : ℝ}
    (ht : t ∈ Ico 0 H)
    (hc : ContinuousOn (fun s => cutCovariance S s f u g) (Icc 0 H)) :
    ContinuousWithinAt (fun s => familyCovarianceFit S n ω s f u g - cutCovariance S s f u g)
      (Ici t) t := by
  have hmem : Icc 0 H ∈ 𝓝[≥] t :=
    mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  exact (familyCovarianceFit_right S n ω t f u g).sub
    ((hc t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin hmem)

theorem familyCovarianceFit_transfer (hrev : S.Reversible) (hH : 0 ≤ H)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
    (hraw : UniformPairL2 M H (fun n ω t u =>
      markedGram S n ω t f u g - markedGramTarget S t f u g))
    (hc : ∀ u ∈ Icc 0 H, ContinuousOn (fun t => cutCovariance S t f u g) (Icc 0 H))
    (hd : ∀ u ∈ Icc 0 H, ContinuousOn (fun t => cutCovariance S t g u f) (Icc 0 H)) :
    UniformPairL2 M H (fun n ω t u => familyCovarianceFit S n ω t f u g - cutCovariance S t f u g) := by
  let : Nonempty (ClockInterval H) := ⟨⟨H,hH,le_rfl⟩⟩
  let E (n : ℕ) (ω : Noise M.toSamplerData n) (t u : ℝ) :=
    familyCovarianceFit S n ω t f u g - cutCovariance S t f u g
  let A n := pairSup H (fun ω t u => markedGram S n ω t f u g - markedGramTarget S t f u g)
  let F n := supError H (fun ω t => S.liveMean n ω (completed n t) f - fluidLiveMean M t f)
  let G n := supError H (fun ω t => S.liveMean n ω (completed n t) g - fluidLiveMean M t g)
  let B n ω := A n ω + (1+H) * (D * F n ω + C * G n ω)
  have hF := liveMean_uniform S hrev hH hf bf
  have hG := liveMean_uniform S hrev hH hg bg
  have hB : RowL2 M B := hraw.rowL2.add
    (((hF.2.const_mul D).add (hG.2.const_mul C)).const_mul (1+H))
  have hbound n ω (z : ClockInterval H × ClockInterval H) : |E n ω z.1 z.2| ≤ B n ω := by
    apply (familyCovarianceFit_bound S bf bg n ω z.1.2 z.2.2).trans
    exact add_le_add (le_ciSup (hraw.1 n ω) z)
      (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (le_ciSup (hF.1 n ω) z.1) ((abs_nonneg _).trans (bg 0)))
        (mul_le_mul_of_nonneg_left (le_ciSup (hG.1 n ω) z.2) ((abs_nonneg _).trans (bf 0))))
        (by positivity))
  have hb n ω : BddAbove (range fun z : ClockInterval H × ClockInterval H => |E n ω z.1 z.2|) :=
    ⟨B n ω, forall_mem_range.mpr (hbound n ω)⟩
  have hm n : Measurable (pairSup H (E n)) := by
    apply measurable_pairSup_of_right hH
      (fun t _ u _ => (measurable_familyCovarianceFit S n t u hf hg).sub_const _)
      (fun ω t ht u hu => error_right S n ω ht (hc u hu)) _ (hb n)
    intro ω t ht u hu
    simp only [familyCovarianceFit_comm S n ω t f, cutCovariance_comm S t f]
    exact error_right S n ω hu (hd t ht)
  have he n ω : ‖pairSup H (E n) ω‖ ≤ B n ω := by
    rw [Real.norm_of_nonneg (show 0 ≤ pairSup H (E n) ω from Real.iSup_nonneg fun _ => abs_nonneg _)]
    exact ciSup_le (hbound n ω)
  have h : RowL2 M (fun n => pairSup H (E n)) :=
    ⟨fun n => (hB.1 n).mono' (hm n).aestronglyMeasurable (ae_of_all _ (he n)),
      squeeze_zero (fun _ => lpNorm_nonneg) (fun n => lpNorm_mono_real (hB.1 n) (he n)) hB.2⟩
  exact ⟨hb,hm,h.integral_sq⟩

end ParticleReview
