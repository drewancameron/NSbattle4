module

public import CompletedEvidenceComparison
public import LiveSupMoments

/-! # Uniform path moments of the completed evidence (G5.55, G5.65) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

/-- The supremum of the exact-width completed evidence fluctuation has bounded
moments of every positive integer order on the original rows, including the
assigned terminal observation of a partial cell. -/
theorem evidence_sup_moment_order (M : Model d) (F : Tests M m l) {H : ℝ} (hH : 0 ≤ H)
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n,
      let Z := supError H (fun ω t => fluctuation M F n ω t .evidence)
      MemLp Z p (runLaw M.toSamplerData n) ∧ lpNorm Z p (runLaw M.toSamplerData n) ≤ C := by
  obtain ⟨C,_,hC⟩ := centeredRecord_sup_moment_order M p hp hH
  obtain ⟨K,hK⟩ := live_sup_moment_order M F hH F.likelihoodIndex p hp
  have hb (x) : |M.likelihood x| ≤ 1 := (abs_of_pos (M.likelihood_pos x)).le.trans (M.likelihood_le_one x)
  have hf : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  refine ⟨2+(1+H)*C+H*K,?_⟩
  intro n Z
  let N := population n
  let μ := runLaw M.toSamplerData n
  let X := supError H (fun ω s => centeredRecord M n ω s M.likelihood)
  let V := supError H (fun ω s => fluctuation M F n ω s (.live F.likelihoodIndex))
  let D := (fun _ : Noise M.toSamplerData n => (2:ℝ)) + (1+H) • X + H • V
  have hX (ω) (t : ClockInterval H) : |centeredRecord M n ω t M.likelihood| ≤ X ω := by
    apply le_ciSup (f := fun s : ClockInterval H => |centeredRecord M n ω s M.likelihood|) _ t
    refine ⟨2*sqrt N*(1+H),forall_mem_range.mpr fun s => ?_⟩
    exact (abs_centeredRecord_le M n ω s.2.1 hf hb).trans (by rw [mul_one]; gcongr; exact s.2.2)
  have hV (ω) (t : ClockInterval H) : |fluctuation M F n ω t (.live F.likelihoodIndex)| ≤ V ω := by
    apply le_ciSup (f := fun s : ClockInterval H => |fluctuation M F n ω s (.live F.likelihoodIndex)|) _ t
    refine ⟨sqrt N*(1+1),forall_mem_range.mpr fun s => ?_⟩
    simp only [fluctuation,observation,centre,F.likelihood_eq,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply (abs_sub ..).trans (add_le_add _ (abs_fluidMean_borel_le M s.2.1 hb))
    rw [liveMean,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2),div_le_one (by positivity)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hb _)).trans_eq (by simp [Label]))
  have hmesh : 2 / sqrt N ≤ 2 := div_le_self (by norm_num) (by
    rw [one_le_sqrt]; unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hw {x s : ℝ} (hs : 0 ≤ s) : |r s * x| ≤ |x| := by
    rw [abs_mul,abs_of_pos (show 0 < r s from exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have hbound (ω) (t : ClockInterval H) : |fluctuation M F n ω t .evidence| ≤ D ω := by
    let x := fun s => centeredRecord M n ω s M.likelihood
    let v := fun s => fluctuation M F n ω s (.live F.likelihoodIndex)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => r s * (x s - v s)) (a := 0) (b := (t:ℝ)) (C := X ω + V ω) (fun s hs => by
        rw [uIoc_of_le t.2.1] at hs
        let u : ClockInterval H := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
        exact (hw hs.1.le).trans ((abs_sub ..).trans (add_le_add (hX ω u) (hV ω u))))
    rw [sub_zero,abs_of_nonneg t.2.1] at hi
    have hn := add_nonneg ((abs_nonneg _).trans (hX ω t)) ((abs_nonneg _).trans (hV ω t))
    have hproj := (abs_add_le (r t * x t) (∫ s in 0..(t:ℝ), r s * (x s - v s))).trans
      (add_le_add ((hw t.2.1).trans (hX ω t)) (hi.trans (mul_le_mul_of_nonneg_left t.2.2 hn)))
    have h := abs_sub_le (fluctuation M F n ω t .evidence) (evidenceLiveProjection M F n ω t) 0
    simp only [sub_zero] at h
    apply (h.trans (add_le_add ((abs_completedEvidence_sub_liveProjection M F n ω t.2.1).trans hmesh) hproj)).trans_eq
    change 2+(X ω+(X ω+V ω)*H) = 2+(1+H)*X ω+H*V ω
    ring
  have hm : Measurable Z := by
    apply measurable_supError_of_right hH
    · intro t _
      exact ((measurable_total _ n (completed n t)).sub_const M.evidence).const_mul _
    · intro ω t _
      have hj : Tendsto (fun s => total M.toSamplerData n ω (completed n s)) (𝓝[≥] t)
          (𝓝 (total M.toSamplerData n ω (completed n t))) :=
        tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun s hs =>
          congrArg (total M.toSamplerData n ω) hs.symm)
      exact (hj.sub_const M.evidence).const_mul _
    · exact fun ω => ⟨D ω,fun t ht => hbound ω ⟨t,ht⟩⟩
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hd (ω) : ‖Z ω‖ ≤ D ω :=
    (Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)).trans_le (ciSup_le (hbound ω))
  obtain ⟨hx,hxc⟩ := hC n _ hf 1 hb
  obtain ⟨hv,hvc⟩ := hK n
  have h₁ : MemLp ((fun _ : Noise M.toSamplerData n => (2:ℝ)) + (1+H) • X) p μ :=
    (memLp_const _).add (hx.const_smul _)
  have hD : MemLp D p μ := h₁.add (hv.const_smul _)
  refine ⟨hD.mono' hm.aestronglyMeasurable (ae_of_all _ hd),(lpNorm_mono_real hD hd).trans ?_⟩
  have hp' : (1 : ENNReal) ≤ p := by exact_mod_cast hp
  apply (lpNorm_add_le h₁ hp').trans
  refine add_le_add ((lpNorm_add_le (memLp_const _) hp').trans ?_) ?_
  · simp only [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ 1+H)]
    simp [μ, hp.ne', X, mul_le_mul_of_nonneg_left (by simpa using hxc) (show 0 ≤ 1+H by positivity)]
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hH]
    exact mul_le_mul_of_nonneg_left hvc hH

end NestedSampling
