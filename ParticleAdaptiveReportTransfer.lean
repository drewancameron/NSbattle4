module

public import RecordCutSupMoments

/-! # Transfer of all mixed moments from a finite report vector CLT -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview
variable {d a : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- All monomials, allowing repeated coordinates and the empty product. -/
structure ReportMoments (M : Model d) (X : (n : ℕ) → Noise M.toSamplerData n → Fin a → ℝ)
    (Z : Ω → Fin a → ℝ) (Q : Measure Ω) : Prop where
  mixed : ∀ (k : ℕ) (j : Fin k → Fin a),
    (∀ n, Integrable (fun ω => ∏ b, X n ω (j b)) (runLaw M.toSamplerData n)) ∧
    Integrable (fun w => ∏ b, Z w (j b)) Q ∧
    Tendsto (fun n => ∫ ω, ∏ b, X n ω (j b) ∂runLaw M.toSamplerData n)
      atTop (𝓝 (∫ w, ∏ b, Z w (j b) ∂Q))
  mean : ∀ i, Tendsto (fun n => ∫ ω, X n ω i ∂runLaw M.toSamplerData n)
    atTop (𝓝 (∫ w, Z w i ∂Q))
  second : ∀ i j, Tendsto (fun n => ∫ ω, X n ω i * X n ω j ∂runLaw M.toSamplerData n)
    atTop (𝓝 (∫ w, Z w i * Z w j ∂Q))

variable {M : Model d} {X : (n : ℕ) → Noise M.toSamplerData n → Fin a → ℝ}
  {Z : Ω → Fin a → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]

private theorem report_square_product_bound
    (hm : ∀ n i, Measurable (fun ω => X n ω i))
    (hb : ∀ i (k : ℕ), 0 < k → ∃ D : ℝ, ∀ n,
      MemLp (fun ω => X n ω i) k (runLaw M.toSamplerData n) ∧
      lpNorm (fun ω => X n ω i) k (runLaw M.toSamplerData n) ≤ D)
    (k : ℕ) (j : Fin k → Fin a) :
    ∃ C : ℝ, ∀ n,
      Integrable (fun ω => (∏ a, X n ω (j a))^2) (runLaw M.toSamplerData n) ∧
      (∫ ω, (∏ a, X n ω (j a))^2 ∂runLaw M.toSamplerData n) ≤ C := by
  rcases k.eq_zero_or_pos with rfl|hk
  · exact ⟨1,fun n => by simp⟩
  have h2 : 0 < k*2 := by omega
  choose C hC using fun i => hb i (k*2) h2
  refine ⟨(∑ i, C i)^(k*2),fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let U (i : Fin a) := fun ω => ‖X n ω i‖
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
  have hb ω : ‖(∏ a, X n ω (j a))^2‖ ≤ (∑ i, U i) ω ^ (k*2) := by
    rw [norm_pow,pow_mul,norm_prod]
    apply pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have h (a : Fin k) : ‖X n ω (j a)‖ ≤ (∑ i, U i) ω := by
      rw [Finset.sum_apply]
      exact Finset.single_le_sum (f := fun i => U i ω) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ (j a))
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun a _ => norm_nonneg _)
      (fun a _ => h a)
  have hm := (Finset.measurable_fun_prod Finset.univ fun a _ =>
    hm n (j a)).pow_const 2
  have h := hi.mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  exact ⟨h,(integral_mono h hi fun ω => (le_abs_self _).trans (hb ω)).trans he⟩

/-- The order 2k coordinate bounds control the square of each degree k product.
The limit law need not be Gaussian. -/
theorem reportMoments_of_clt
    (h : TendstoInDistribution X atTop Z (runLaw M.toSamplerData) Q)
    (hm : ∀ n i, Measurable (fun ω => X n ω i))
    (hb : ∀ i (k : ℕ), 0 < k → ∃ D : ℝ, ∀ n,
      MemLp (fun ω => X n ω i) k (runLaw M.toSamplerData n) ∧
      lpNorm (fun ω => X n ω i) k (runLaw M.toSamplerData n) ≤ D) :
    ReportMoments M X Z Q := by
  have mixed (k : ℕ) (j : Fin k → Fin a) :
      (∀ n, Integrable (fun ω => ∏ b, X n ω (j b)) (runLaw M.toSamplerData n)) ∧
      Integrable (fun w => ∏ b, Z w (j b)) Q ∧
      Tendsto (fun n => ∫ ω, ∏ b, X n ω (j b) ∂runLaw M.toSamplerData n)
        atTop (𝓝 (∫ w, ∏ b, Z w (j b) ∂Q)) := by
    have hc : Continuous (fun z : Fin a → ℝ => ∏ b, z (j b)) :=
      continuous_finsetProd _ fun b _ => continuous_apply _
    have hd := h.continuous_comp hc
    obtain ⟨B,hB⟩ := report_square_product_bound hm hb k j
    refine ⟨?_,integral_tendsto_of_dist_and_row_sq_bound hd (B := B) hB⟩
    exact fun n => ((memLp_two_iff_integrable_sq
      (hd.forall_aemeasurable n).aestronglyMeasurable).mpr (hB n).1).integrable (by norm_num)
  refine ⟨mixed,fun i => ?_,fun i j => ?_⟩
  · simpa [Fin.prod_univ_one] using (mixed 1 (fun _ => i)).2.2
  · simpa [Fin.prod_univ_two] using (mixed 2 ![i,j]).2.2

end ParticleReview
