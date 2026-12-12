module

public import ObservationSupMoments
public import RecordCutEvaluationMoments

/-! # Full path moments on the common Gaussian law (G5.65–69) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

/-- The full raw vector supremum is Borel. Clamp real times to the interval
so the countable right-continuity argument includes the assigned value at H. -/
theorem measurable_fluctuation_pathSup (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (n : ℕ) : Measurable (fun ω => pathSup H (fluctuation M F n ω)) := by
  let X := fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) => fluctuation M F n ω t
  let e := fun ω (s : ℝ) => ‖X ω (projIcc 0 H hH s)‖
  have hX : finiteJumpExpansion X := finiteJumpExpansion_fluctuation M F hH id n
  have he : (fun ω => pathSup H (fluctuation M F n ω)) = supError H e := by
    funext ω
    apply iSup_congr
    intro t
    simp only [e,X,projIcc_of_mem _ t.2,abs_norm]
  rw [he]
  apply measurable_supError_of_right hH
  · exact fun s _ => (hX.measurable_value _).norm
  · intro ω s _
    exact (hX.cadlag ω _).1.norm.comp continuous_projIcc.continuousWithinAt
      (fun _ h => monotone_projIcc hH h)
  · intro ω
    obtain ⟨B,hB⟩ := hX.bounded ω
    exact ⟨B,fun s _ => (abs_norm _).le.trans (hB (mem_range_self (projIcc 0 H hH s)))⟩

private theorem sup_difference_le {ι : Type*} [Fintype ι] (hH : 0 ≤ H)
    (w : ℝ → ι → ℝ) (x : LimitPaths H ι) {E : ℝ}
    (hb : BddAbove (range fun t : ClockInterval H => ‖w t‖))
    (h : ∀ t : ClockInterval H, ‖w t - x t‖ ≤ E) : ‖pathSup H w - ‖x‖‖ ≤ E := by
  have hE : 0 ≤ E := (norm_nonneg _).trans (h ⟨0,le_rfl,hH⟩)
  have hS : 0 ≤ pathSup H w := Real.iSup_nonneg fun _ => norm_nonneg _
  have h₁ : pathSup H w ≤ E + ‖x‖ := Real.iSup_le
    (fun t => (norm_le_norm_sub_add _ _).trans (add_le_add (h t) (x.norm_coe_le_norm t)))
    (add_nonneg hE (norm_nonneg _))
  have h₂ : ‖x‖ ≤ E + pathSup H w := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    refine Real.iSup_le (fun t => (norm_le_norm_sub_add _ (w t)).trans ?_) (add_nonneg hE hS)
    exact add_le_add ((norm_sub_rev _ _).le.trans (h t)) (le_ciSup hb t)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem pathValue_sup_eq_norm {ι : Type*} [Fintype ι] (w : LimitPaths H ι) :
    pathSup H (pathValue w) = ‖w‖ := by
  rw [ContinuousMap.norm_eq_iSup_norm,pathSup]
  exact iSup_congr fun t => by simp [pathValue,t.2]

private theorem mean_zero_of_gaussian_path (M : Model d) (F : Tests M m l)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) (hg : GaussianPathLaw M F H ν)
    (t : ClockInterval H) (c : Coord m l) : (∫ w, pathValue w t c ∂ν.toMeasure) = 0 := by
  have h := (hg.2 1 (fun _ => t) (fun _ => c) (fun _ => 1)).2
  simp only [Fin.sum_univ_one,one_mul] at h
  have hm : Measurable (fun w : LimitPaths H (Coord m l) => w t c) :=
    (show Continuous (fun w : LimitPaths H (Coord m l) => w t c) from
      (continuous_apply c).comp (continuous_eval_const t)).measurable
  have he := integral_id_gaussianReal (μ := 0) (v := (limitCov M F t c t c).toNNReal)
  rw [← h,integral_map hm.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable] at he
  simpa [pathValue,t.2] using he

private theorem moving_product_of_uniform_approximation {ι : Type*} [Fintype ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (hH : 0 ≤ H)
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : ProbabilityMeasure (LimitPaths H ι))
    (W : (n : ℕ) → Ω n → ℝ → ι → ℝ) (X : (n : ℕ) → Ω n → LimitPaths H ι)
    (hW : ∀ n (t : ClockInterval H), Measurable (fun ω => W n ω t))
    (hX : TendstoInDistribution X atTop id P Q.toMeasure) (hmX : ∀ n, Measurable (X n))
    (E : (n : ℕ) → Ω n → ℝ) (hmE : ∀ n, Measurable (E n)) (hiE : ∀ n, MemLp (E n) 2 (P n))
    (htE : Tendsto (fun n => lpNorm (E n) 2 (P n)) atTop (𝓝 0))
    (hclose : ∀ n ω (t : ClockInterval H), ‖W n ω t - X n ω t‖ ≤ E n ω)
    {k : ℕ} (φ : ℕ → ℕ) (hφ : StrictMono φ) (c : Fin k → ι)
    (t : ℕ → Fin k → ClockInterval H) (u : Fin k → ClockInterval H) (ht : Tendsto t atTop (𝓝 u)) :
    TendstoInDistribution (fun n ω => coordinateProduct (t n) c (W (φ n) ω)) atTop
      (fun w => coordinateProduct u c (pathValue w)) (fun n => P (φ n)) Q.toMeasure := by
  let A := fun n (ω : Ω (φ n)) j => W (φ n) ω (t n j) (c j)
  let B := fun n (ω : Ω (φ n)) j => X (φ n) ω (t n j) (c j)
  let Z := fun (w : LimitPaths H ι) j => w (u j) (c j)
  let f (z : LimitPaths H ι × (Fin k → ℝ)) := fun j => z.1 (projIcc 0 H hH (z.2 j)) (c j)
  have hf : Continuous f := continuous_pi fun j => (continuous_apply (c j)).comp
    (continuous_eval.comp (continuous_fst.prodMk ((show Continuous (projIcc 0 H hH) from continuous_projIcc).comp
      ((continuous_apply j).comp continuous_snd))))
  have hx : TendstoInDistribution (fun n => X (φ n)) atTop id (fun n => P (φ n)) Q.toMeasure :=
    ⟨fun n => hX.forall_aemeasurable (φ n),hX.aemeasurable_limit,hX.tendsto.comp hφ.tendsto_atTop⟩
  have ht' : Tendsto (fun n j => (t n j : ℝ)) atTop (𝓝 (fun j => (u j : ℝ))) :=
    tendsto_pi_nhds.mpr fun j => continuous_subtype_val.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp ht j)
  have hB : TendstoInDistribution B atTop Z (fun n => P (φ n)) Q.toMeasure := by
    apply ((pair_deterministic_rows hx (fun n => hmX (φ n)) ht').continuous_comp hf).congr
    · exact fun n => ae_of_all _ fun ω => funext fun j => by simp [f,B,projIcc_of_mem _ (t n j).2]
    · exact ae_of_all _ fun w => funext fun j => by simp [f,Z,projIcc_of_mem _ (u j).2]
  have hA : TendstoInDistribution A atTop Z (fun n => P (φ n)) Q.toMeasure := by
    apply perturbation_of_row_L2 hB
      (fun n => Measurable.of_eval fun j => (measurable_pi_apply _).comp (hW _ _))
      (fun n => Measurable.of_eval fun j => (measurable_pi_apply _).comp
        (ContinuousMap.measurable_iff_eval.mp (hmX _) _))
      (fun n => hmE (φ n)) (fun n => hiE (φ n)) (htE.comp hφ.tendsto_atTop)
    intro n ω
    have h0 := (norm_nonneg _).trans (hclose (φ n) ω ⟨0,le_rfl,hH⟩)
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun j => ?_
    exact (norm_le_pi_norm (W (φ n) ω (t n j) - X (φ n) ω (t n j)) (c j)).trans (hclose _ _ _)
  have hp : Continuous (fun x : Fin k → ℝ => ∏ j, x j) :=
    continuous_finsetProd _ (fun j _ => continuous_apply j)
  apply (hA.continuous_comp hp).congr (fun _ => ae_of_all _ fun _ => rfl)
  exact ae_of_all _ fun w => by simp [Z,coordinateProduct,pathValue,fun j => (u j).2]

private theorem pathMoments_of_uniform_approximation (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) (hg : GaussianPathLaw M F H ν)
    (W : (n : ℕ) → Noise M.toSamplerData n → ℝ → Coord m l → ℝ)
    (hW : ∀ n (t : ClockInterval H), Measurable (fun ω => W n ω t))
    (hb : ∀ n ω, BddAbove (range fun t : ClockInterval H => ‖W n ω t‖))
    (hm : ∀ n, Measurable (fun ω => pathSup H (W n ω)))
    (hr : ∀ j : ℕ, ∃ B : ℝ, ∀ n,
      Integrable (fun ω => pathSup H (W n ω) ^ j) (runLaw M.toSamplerData n) ∧
      (∫ ω, pathSup H (W n ω) ^ j ∂runLaw M.toSamplerData n) ≤ B)
    (X : (n : ℕ) → Noise M.toSamplerData n → LimitPaths H (Coord m l))
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν.toMeasure)
    (hmX : ∀ n, Measurable (X n)) (E : (n : ℕ) → Noise M.toSamplerData n → ℝ)
    (hmE : ∀ n, Measurable (E n)) (hiE : ∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n))
    (htE : Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0))
    (hclose : ∀ n ω (t : ClockInterval H), ‖W n ω t - X n ω t‖ ≤ E n ω) :
    PathMoments M F H W ν := by
  have hs : TendstoInDistribution (fun n ω => pathSup H (W n ω)) atTop
      (fun w => pathSup H (pathValue w)) (runLaw M.toSamplerData) ν.toMeasure := by
    have hn := hX.continuous_comp (g := fun x => ‖x‖) continuous_norm
    have h := perturbation_of_row_L2 hn hm (fun n => (hmX n).norm) hmE hiE htE
      (fun n ω => sup_difference_le hH (W n ω) (X n ω) (hb n ω) (hclose n ω))
    exact h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun w => (pathValue_sup_eq_norm w).symm)
  have hpow (p : ℕ) :
      Integrable (fun w => pathSup H (pathValue w) ^ p) ν.toMeasure ∧
      Tendsto (fun n => ∫ ω, pathSup H (W n ω) ^ p ∂runLaw M.toSamplerData n) atTop
        (𝓝 (∫ w, pathSup H (pathValue w) ^ p ∂ν.toMeasure)) := by
    obtain ⟨B,hB⟩ := hr (p*2)
    exact integral_tendsto_of_dist_and_row_sq_bound (hs.continuous_comp (continuous_id.pow p))
      (B := B) (fun n => by simpa only [Function.comp_apply, ← pow_mul] using hB n)
  have he := evaluationMoments_of_moving_product_clt (W := W) (Q := ν) (K := limitCov M F)
    hb hr (fun p => (hpow p).1)
    (fun _ => moving_product_of_uniform_approximation hH (runLaw M.toSamplerData) ν W X
      hW hX hmX E hmE hiE htE hclose)
    (mean_zero_of_gaussian_path M F ν hg) hg.1
  exact ⟨fun n j => ((hr j).choose_spec n).1, fun j => (hpow j).1,
    fun k _ => ⟨_,fun n => ((hr (2*k)).choose_spec n).2⟩, fun j _ => (hpow j).2,
    he.mixed,he.uniformMean,he.uniformCov⟩

/-- The seven moment fields of the challenge for both versions of the full
physical observation. All limiting moments are evaluated on the same Gaussian
path law that appears in the two convergence hypotheses. -/
theorem fullObservation_pathMoments (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) (hg : GaussianPathLaw M F H ν)
    (X : (n : ℕ) → Noise M.toSamplerData n → LimitPaths H (Coord m l))
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν.toMeasure)
    (hmX : ∀ n, Measurable (X n)) (E : (n : ℕ) → Noise M.toSamplerData n → ℝ)
    (hmE : ∀ n, Measurable (E n)) (hiE : ∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n))
    (htE : Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0))
    (hclose : ∀ n ω (t : ClockInterval H), ‖fluctuation M F n ω t - X n ω t‖ ≤ E n ω)
    (hpoly : TendstoInDistribution (fun n ω => polygonPath (by omega : 0 < n+2) H (fluctuation M F n ω))
      atTop id (runLaw M.toSamplerData) ν.toMeasure) :
    PathMoments M F H (fluctuation M F) ν ∧
      PathMoments M F H (fun n ω => polygon H (n+2) (fluctuation M F n ω)) ν := by
  have hf (n) (t : ClockInterval H) : Measurable (fun ω => fluctuation M F n ω t) :=
    (finiteJumpExpansion_fluctuation M F hH id n).measurable_value t
  have hrow := observation_pathSup_integral_pow M F hH id
  let P := fun n ω => polygonPath (by omega : 0 < n+2) H (fluctuation M F n ω)
  have hp n : Measurable (P n) := measurable_polygonPath (by omega) _ (fun t ht j =>
    (measurable_pi_apply _).comp (hf n ⟨t,ht⟩))
  refine ⟨pathMoments_of_uniform_approximation M F hH ν hg _ hf
    (fun n ω => (finiteJumpExpansion_fluctuation M F hH id n).bounded ω)
    (measurable_fluctuation_pathSup M F hH) (fun j => ⟨_,fun n => ((hrow j).choose_spec n).1⟩)
    X hX hmX E hmE hiE htE hclose, ?_⟩
  have hnm (n) : Measurable (fun ω => pathSup H (polygon H (n+2) (fluctuation M F n ω))) := by
    have he (ω) : pathSup H (polygon H (n+2) (fluctuation M F n ω)) = ‖P n ω‖ :=
      (ContinuousMap.norm_eq_iSup_norm (P n ω)).symm
    rw [funext he]
    exact (hp n).norm
  refine pathMoments_of_uniform_approximation M F hH ν hg
    (fun n ω => polygon H (n+2) (fluctuation M F n ω))
    (fun n t => ContinuousMap.measurable_iff_eval.mp (hp n) t)
    (fun n ω => ⟨‖P n ω‖,forall_mem_range.mpr ((P n ω).norm_coe_le_norm)⟩)
    hnm (fun j => ⟨_,fun n => ((hrow j).choose_spec n).2⟩)
    P hpoly hp (fun _ _ => 0) (fun _ => measurable_const) (fun _ => memLp_const (0:ℝ)) ?_ ?_
  · simp
  · intro n ω t
    change ‖P n ω t - P n ω t‖ ≤ 0
    simp

end NestedSampling
