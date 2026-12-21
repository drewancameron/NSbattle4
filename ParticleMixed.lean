module

public import ParticleMoments
public import ParticleHitMoments
public import ParticleTotalMoments
import RecordCutSupMoments

/-! # Every fixed mixed moment of the joint physical report vector -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d p k : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

private theorem eval_moment {X : (n : ℕ) → Noise M.toSamplerData n → ℝ → ℝ}
    (t : ClockInterval H) (hm : ∀ n, Measurable (fun ω => X n ω t))
    (hb : ∀ n ω, BddAbove (range (fun s : ClockInterval H => |X n ω s|)))
    {C : ℝ} (hu : ∀ n, MemLp (supError H (X n)) k (runLaw M.toSamplerData n) ∧
      lpNorm (supError H (X n)) k (runLaw M.toSamplerData n) ≤ C) (n : ℕ) :
    MemLp (fun ω => X n ω t) k (runLaw M.toSamplerData n) ∧
      lpNorm (fun ω => X n ω t) k (runLaw M.toSamplerData n) ≤ C := by
  have h ω : ‖X n ω t‖ ≤ supError H (X n) ω := le_ciSup (hb n ω) t
  exact ⟨(hu n).1.mono' (hm n).aestronglyMeasurable (ae_of_all _ h),
    (lpNorm_mono_real (hu n).1 h).trans (hu n).2⟩

theorem reportValue_moments (hrev : S.Reversible) (q : Report d H) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ n, MemLp (reportValue S q n) k (runLaw M.toSamplerData n) ∧
      lpNorm (reportValue S q n) k (runLaw M.toSamplerData n) ≤ C := by
  have hH := q.time.2.1.trans q.time.2.2
  obtain ⟨B,hb⟩ := q.bounded
  have hB := (abs_nonneg _).trans (hb 0)
  have hm (n : ℕ) : Measurable (fun ω => reportValue S q n ω) := measurable_reportValue S q n
  change ∃ C : ℝ, ∀ n, MemLp (fun ω => reportValue S q n ω) k (runLaw M.toSamplerData n) ∧
      lpNorm (fun ω => reportValue S q n ω) k (runLaw M.toSamplerData n) ≤ C
  unfold reportValue at hm ⊢
  cases he : q.kind with
  | threshold i =>
    obtain ⟨C,_,hh⟩ := hit_moments S hrev q.time.2.1 (q.interior i he) q.measurable q.bounded i k hk
    exact ⟨C,hh⟩
  | record =>
    rw [he] at hm
    obtain ⟨C,_,hc⟩ := S.centeredRecord_sup_moment hrev k hk hH
    refine ⟨C*B,eval_moment (X := fun n ω t => S.centeredRecord n ω t q.mark)
      q.time hm ?_ (fun n => hc n q.measurable hb)⟩
    intro n ω
    refine ⟨2*Real.sqrt (population n)*(1+H)*B,forall_mem_range.mpr fun s => ?_⟩
    exact (S.abs_centeredRecord_le n ω s.2.1 q.measurable hb).trans (by gcongr; exact s.2.2)
  | total =>
    rw [he] at hm
    obtain ⟨C,hc⟩ := total_sup_moments S hrev hH q.measurable hb k hk
    refine ⟨C,eval_moment (X := fun n ω t => totalFluctuation S n ω t q.mark)
      q.time hm ?_ hc⟩
    intro n ω
    let z (j : ℕ) := |Real.sqrt (population n) *
      (gridTotal S q.mark n ω j - ∫ x, q.mark x ∂M.prior)|
    apply ((Finset.range (completed n H+1)).finite_toSet.image z).bddAbove.mono
    rintro _ ⟨s,rfl⟩
    refine ⟨completed n s,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),rfl⟩
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left s.2.2 (by unfold population; positivity))

private theorem square_product_bound (hrev : S.Reversible) (Q : Fin p → Report d H)
    (j : Fin k → Fin p) :
    ∃ C : ℝ, ∀ n,
      Integrable (fun ω => (∏ a, reportValue S (Q (j a)) n ω)^2) (runLaw M.toSamplerData n) ∧
      (∫ ω, (∏ a, reportValue S (Q (j a)) n ω)^2 ∂runLaw M.toSamplerData n) ≤ C := by
  rcases k.eq_zero_or_pos with rfl|hk
  · exact ⟨1,fun n => by simp⟩
  have h2 : 0 < k*2 := by omega
  choose C hC using fun i => reportValue_moments S hrev (Q i) (k*2) h2
  refine ⟨(∑ i, C i)^(k*2),fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let U (i : Fin p) := fun ω => ‖reportValue S (Q i) n ω‖
  have hu (i) : MemLp (U i) (↑(k*2 : ℕ)) μ := (hC i n).1.norm
  have hs : MemLp (∑ i, U i) (↑(k*2 : ℕ)) μ := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := U) (fun i _ => hu i)
  have hl : lpNorm (∑ i, U i) (↑(k*2 : ℕ)) μ ≤ ∑ i, C i := by
    refine (lpNorm_sum_le (fun i _ => hu i) (by exact_mod_cast h2 : (1:ENNReal) ≤ ↑(k*2:ℕ))).trans
      (Finset.sum_le_sum fun i _ => ?_)
    unfold U
    rw [lpNorm_norm (hC i n).1.aestronglyMeasurable]
    exact (hC i n).2
  have hn ω : 0 ≤ (∑ i, U i) ω := by
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨hi,he⟩ := integral_nonneg_pow_bound h2 hn hs hl
  have hb ω : ‖(∏ a, reportValue S (Q (j a)) n ω)^2‖ ≤ (∑ i, U i) ω ^ (k*2) := by
    rw [norm_pow,pow_mul,norm_prod]
    apply pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have h (a : Fin k) : ‖reportValue S (Q (j a)) n ω‖ ≤ (∑ i, U i) ω := by
      rw [Finset.sum_apply]
      exact Finset.single_le_sum (f := fun i => U i ω) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ (j a))
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun a _ => norm_nonneg _)
      (fun a _ => h a)
  have hm := (Finset.measurable_fun_prod Finset.univ fun a _ =>
    measurable_reportValue S (Q (j a)) n).pow_const 2
  have h := hi.mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  exact ⟨h,(integral_mono h hi fun ω => (le_abs_self _).trans (hb ω)).trans he⟩

/-- Any monomial of the selected fluctuations has a convergent expectation
under the physical row laws. Indices may repeat and the empty product is one. -/
theorem report_mixed_moments (hrev : S.Reversible) (hH : 0 ≤ H)
    (Q : Fin p → Report d H) (j : Fin k → Fin p) :
    let G := multivariateGaussian 0 (reportCov S Q)
    (∀ n, Integrable (fun ω => ∏ a, reportValue S (Q (j a)) n ω) (runLaw M.toSamplerData n)) ∧
    Integrable (fun z => ∏ a, z (j a)) G ∧
    Tendsto (fun n => ∫ ω, ∏ a, reportValue S (Q (j a)) n ω ∂runLaw M.toSamplerData n)
      atTop (𝓝 (∫ z, ∏ a, z (j a) ∂G)) := by
  intro G
  have hc : Continuous (fun z : EuclideanSpace ℝ (Fin p) => ∏ a, z (j a)) :=
    continuous_finsetProd _ fun a _ => PiLp.continuous_apply _ _ _
  have hd := (report_joint_clt S hrev hH Q).2.1.continuous_comp hc
  obtain ⟨B,hb⟩ := square_product_bound S hrev Q j
  refine ⟨?_,integral_tendsto_of_dist_and_row_sq_bound hd (B := B) hb⟩
  exact fun n => ((memLp_two_iff_integrable_sq
    (hd.forall_aemeasurable n).aestronglyMeasurable).mpr (hb n).1).integrable (by norm_num)

end ParticleReview
