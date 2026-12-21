module

public import ParticleLiveMoments
public import ParticleTotalProjection
import MovingCutMeasurability

/-! # All-order moments for scheduled completed signed totals -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- G5.65 with the exact widths. The envelope also covers any final
fractional cell, where the physical total retains its last grid value. -/
theorem total_sup_moments (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n,
      let Z := supError H (fun ω t => totalFluctuation S n ω t f)
      MemLp Z p (runLaw M.toSamplerData n) ∧ lpNorm Z p (runLaw M.toSamplerData n) ≤ C := by
  obtain ⟨C,_,hC⟩ := S.centeredRecord_sup_moment hrev p hp hH
  obtain ⟨K,hK⟩ := live_sup_moment_order_borel S hrev hH p hp B
  have hB := (abs_nonneg _).trans (hb 0)
  refine ⟨3*B+(1+H)*(C*B)+H*K,?_⟩
  intro n Z
  let N := population n
  let μ := runLaw M.toSamplerData n
  let X := supError H (fun ω s => S.centeredRecord n ω s f)
  let V := supError H (fun ω s => markedLiveFluctuation S n ω s f)
  let D := (fun _ : Noise M.toSamplerData n => 3*B) + (1+H) • X + H • V
  have hX (ω) (t : ClockInterval H) : |S.centeredRecord n ω t f| ≤ X ω := by
    apply le_ciSup (f := fun s : ClockInterval H => |S.centeredRecord n ω s f|) _ t
    refine ⟨2*sqrt N*(1+H)*B,forall_mem_range.mpr fun s => ?_⟩
    exact (S.abs_centeredRecord_le n ω s.2.1 hf hb).trans (by gcongr; exact s.2.2)
  have hV (ω) (t : ClockInterval H) : |markedLiveFluctuation S n ω t f| ≤ V ω := by
    apply le_ciSup (f := fun s : ClockInterval H => |markedLiveFluctuation S n ω s f|) _ t
    refine ⟨sqrt N*(B+B),forall_mem_range.mpr fun s => ?_⟩
    rw [markedLiveFluctuation,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply (abs_sub ..).trans (add_le_add _ (abs_fluidMean_borel_le M s.2.1 hb))
    rw [RefreshSchedule.liveMean,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2),
      div_le_iff₀ (by positivity)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hb _)).trans_eq
      (by simp [Label,mul_comm]))
  have hmesh : 3*B / sqrt N ≤ 3*B := div_le_self (by positivity) (by
    rw [one_le_sqrt]; unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hw {x s : ℝ} (hs : 0 ≤ s) : |r s * x| ≤ |x| := by
    rw [abs_mul,abs_of_pos (show 0 < r s from exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have hbound (ω) (t : ClockInterval H) : |totalFluctuation S n ω t f| ≤ D ω := by
    let x := fun s => S.centeredRecord n ω s f
    let v := fun s => markedLiveFluctuation S n ω s f
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => r s * (x s - v s)) (a := 0) (b := (t:ℝ)) (C := X ω + V ω) (fun s hs => by
        rw [uIoc_of_le t.2.1] at hs
        let u : ClockInterval H := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
        exact (hw hs.1.le).trans ((abs_sub ..).trans (add_le_add (hX ω u) (hV ω u))))
    rw [sub_zero,abs_of_nonneg t.2.1] at hi
    have hn := add_nonneg ((abs_nonneg _).trans (hX ω t)) ((abs_nonneg _).trans (hV ω t))
    have hproj := (abs_add_le (r t * x t) (∫ s in 0..(t:ℝ), r s * (x s - v s))).trans
      (add_le_add ((hw t.2.1).trans (hX ω t)) (hi.trans (mul_le_mul_of_nonneg_left t.2.2 hn)))
    have h := abs_sub_le (totalFluctuation S n ω t f)
      (r t * x t + ∫ s in 0..(t:ℝ), r s * (x s - v s)) 0
    simp only [sub_zero] at h
    apply (h.trans (add_le_add (((marked_completed_projection S n ω hf hb t.2.1).2).trans hmesh)
      hproj)).trans_eq
    change 3*B+(X ω+(X ω+V ω)*H) = 3*B+(1+H)*X ω+H*V ω
    ring
  have hm : Measurable Z := by
    apply measurable_supError_of_right hH
    · intro t _
      exact ((measurable_totalAt S t hf n).sub_const _).const_mul _
    · intro ω t _
      have hj : Tendsto (fun s => totalAt S s f n ω) (𝓝[≥] t) (𝓝 (totalAt S t f n ω)) :=
        tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun s hs =>
          congrArg (gridTotal S f n ω) hs.symm)
      exact (hj.sub_const _).const_mul _
    · exact fun ω => ⟨D ω,fun t ht => hbound ω ⟨t,ht⟩⟩
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hd (ω) : ‖Z ω‖ ≤ D ω :=
    (Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)).trans_le
      (ciSup_le (hbound ω))
  obtain ⟨hx,hxc⟩ := hC n hf hb
  obtain ⟨hv,hvc⟩ := hK hf hb n
  have h₁ : MemLp ((fun _ : Noise M.toSamplerData n => 3*B) + (1+H) • X) p μ :=
    (memLp_const _).add (hx.const_smul _)
  have hD : MemLp D p μ := h₁.add (hv.const_smul _)
  refine ⟨hD.mono' hm.aestronglyMeasurable (ae_of_all _ hd),(lpNorm_mono_real hD hd).trans ?_⟩
  have hp' : (1 : ENNReal) ≤ p := by exact_mod_cast hp
  apply (lpNorm_add_le h₁ hp').trans
  refine add_le_add ((lpNorm_add_le (memLp_const _) hp').trans ?_) ?_
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ 1+H)]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left hxc (by positivity))
    simp [μ,hp.ne',Real.norm_of_nonneg (by positivity : 0 ≤ 3*B)]
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hH]
    exact mul_le_mul_of_nonneg_left hvc hH

end ParticleReview
