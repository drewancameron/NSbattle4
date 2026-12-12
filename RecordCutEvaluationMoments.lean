module

public import RecordCutMovingEval
import WeakMomentConvergence

/-! # Mixed moments and uniform evaluation estimates (G5.65–68)

Use the same limiting vector law for all evaluations. For any convergent
array of times the degree-k product is controlled in L² by the path
supremum moment of order 2k. Compactness then gives uniformity in the times.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace NestedSampling

variable {ι : Type*} [Fintype ι] {k : ℕ} {H : ℝ}

private theorem norm_coordinateProduct_le (t : Fin k → ClockInterval H) (c : Fin k → ι)
    (w : ℝ → ι → ℝ) (hb : BddAbove (range fun s : ClockInterval H => ‖w s‖)) :
    ‖coordinateProduct t c w‖ ≤ pathSup H w ^ k := by
  rw [Real.norm_eq_abs,coordinateProduct,Finset.abs_prod]
  simpa only [pathSup,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Finset.prod_le_prod₀ (s := Finset.univ) (fun (j : Fin k) _ => abs_nonneg (w (t j) (c j)))
      (fun j _ => (norm_le_pi_norm (w (t j)) (c j)).trans
        (le_ciSup (f := fun s : ClockInterval H => ‖w s‖) hb (t j))))

private theorem pathValue_norm_bdd (w : LimitPaths H ι) :
    BddAbove (range fun s : ClockInterval H => ‖pathValue w s‖) :=
  ⟨‖w‖,forall_mem_range.mpr fun s => by simpa [pathValue,s.2] using w.norm_coe_le_norm s⟩

private theorem sq_coordinateProduct_le (t : Fin k → ClockInterval H) (c : Fin k → ι)
    (w : ℝ → ι → ℝ) (hb : BddAbove (range fun s : ClockInterval H => ‖w s‖)) :
    ‖coordinateProduct t c w ^ 2‖ ≤ pathSup H w ^ (k * 2) := by
  rw [norm_pow,pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_coordinateProduct_le t c w hb) 2

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {W : (n : ℕ) → Ω n → ℝ → ι → ℝ} {Q : ProbabilityMeasure (LimitPaths H ι)}

/-- A varying tuple of times, on arbitrary probability rows. Empty products
and repetitions are allowed. Only the limiting tuple enters the law on Q. -/
theorem mixed_moments_of_product_clt
    (hb : ∀ n ω, BddAbove (range fun s : ClockInterval H => ‖W n ω s‖))
    (hrow : ∀ j : ℕ, ∃ B : ℝ, ∀ n,
      Integrable (fun ω => pathSup H (W n ω) ^ j) (P n) ∧
      (∫ ω, pathSup H (W n ω) ^ j ∂P n) ≤ B)
    (hfin : ∀ j : ℕ, Integrable (fun w => pathSup H (pathValue w) ^ j) Q.toMeasure)
    (c : Fin k → ι) (t : ℕ → Fin k → ClockInterval H) (u : Fin k → ClockInterval H)
    (hd : TendstoInDistribution (fun n ω => coordinateProduct (t n) c (W n ω)) atTop
      (fun w => coordinateProduct u c (pathValue w)) P Q.toMeasure) :
    (∀ n, Integrable (fun ω => coordinateProduct (t n) c (W n ω)) (P n)) ∧
    Integrable (fun w => coordinateProduct u c (pathValue w)) Q.toMeasure ∧
    Tendsto (fun n => ∫ ω, coordinateProduct (t n) c (W n ω) ∂P n) atTop
      (𝓝 (∫ w, coordinateProduct u c (pathValue w) ∂Q.toMeasure)) := by
  obtain ⟨_,hi⟩ := hrow k
  obtain ⟨B,hs⟩ := hrow (k*2)
  have hr n := (hi n).1.mono' (hd.forall_aemeasurable n).aestronglyMeasurable
    (ae_of_all _ fun ω => norm_coordinateProduct_le (t n) c _ (hb n ω))
  have hl := (hfin k).mono' hd.aemeasurable_limit.aestronglyMeasurable
    (ae_of_all _ fun w => norm_coordinateProduct_le u c _ (pathValue_norm_bdd w))
  have hr2 n := (hs n).1.mono' ((hd.forall_aemeasurable n).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => sq_coordinateProduct_le (t n) c _ (hb n ω))
  have hl2 := (hfin (k*2)).mono' (hd.aemeasurable_limit.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun w => sq_coordinateProduct_le u c _ (pathValue_norm_bdd w))
  refine ⟨hr,hl,tendsto_integral_of_dist_and_sq_bound hd hr hl hr2 hl2 (B := B) fun n => ?_⟩
  apply le_trans _ (hs n).2
  exact integral_mono (hr2 n) (hs n).1 fun ω =>
    (le_abs_self _).trans (sq_coordinateProduct_le (t n) c _ (hb n ω))

/-- Uniformity in the entire tuple of observation times follows by taking
a convergent subsequence of any sequence of violating tuples. -/
theorem uniform_mixed_moments_of_product_clt
    (hb : ∀ n ω, BddAbove (range fun s : ClockInterval H => ‖W n ω s‖))
    (hrow : ∀ j : ℕ, ∃ B : ℝ, ∀ n,
      Integrable (fun ω => pathSup H (W n ω) ^ j) (P n) ∧
      (∫ ω, pathSup H (W n ω) ^ j ∂P n) ≤ B)
    (hfin : ∀ j : ℕ, Integrable (fun w => pathSup H (pathValue w) ^ j) Q.toMeasure)
    (hd : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (c : Fin k → ι)
      (t : ℕ → Fin k → ClockInterval H) (u : Fin k → ClockInterval H), Tendsto t atTop (𝓝 u) →
      TendstoInDistribution (fun n ω => coordinateProduct (t n) c (W (φ n) ω)) atTop
        (fun w => coordinateProduct u c (pathValue w)) (fun n => P (φ n)) Q.toMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (c : Fin k → ι) (t : Fin k → ClockInterval H),
      |(∫ ω, coordinateProduct t c (W n ω) ∂P n) -
        (∫ w, coordinateProduct t c (pathValue w) ∂Q.toMeasure)| < ε := by
  apply eventually_all.mpr
  intro c
  by_contra h
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  push Not at hbad
  choose s hs using hbad
  obtain ⟨u,ψ,hψ,hu⟩ := CompactSpace.tendsto_subseq s
  let τ := φ ∘ ψ
  let t := s ∘ ψ
  have hd' := hd τ (hφ.comp hψ) c t u hu
  have hx := (mixed_moments_of_product_clt (W := fun n => W (τ n)) (P := fun n => P (τ n))
    (fun n => hb (τ n)) (fun j => ⟨_,fun n => (hrow j).choose_spec (τ n)⟩)
    hfin c t u hd').2.2
  have hy : Tendsto (fun n => ∫ w, coordinateProduct (t n) c (pathValue w) ∂Q.toMeasure)
      atTop (𝓝 (∫ w, coordinateProduct u c (pathValue w) ∂Q.toMeasure)) := by
    apply tendsto_integral_of_dominated_convergence _ _ (hfin k)
    · exact fun n => ae_of_all _ fun w => norm_coordinateProduct_le (t n) c _ (pathValue_norm_bdd w)
    · refine ae_of_all _ fun w => tendsto_finsetProd _ fun j _ => ?_
      simp only [pathValue,dite_eq_left (t _ j).2,dite_eq_left (u j).2]
      exact (continuous_apply (c j)).continuousAt.tendsto.comp
        (w.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hu j))
    · exact fun n => (hd id strictMono_id c (fun _ => t n) (t n)
        tendsto_const_nhds).aemeasurable_limit.aestronglyMeasurable
  have hzero := (hx.sub hy).abs
  rw [sub_self,abs_zero] at hzero
  obtain ⟨n,hn⟩ := (hzero.eventually_lt_const hε).exists
  exact (hs (ψ n)).not_gt hn

/-- The three evaluation fields of PathMoments for a projected list. -/
structure EvaluationMoments (H : ℝ) (P : (n : ℕ) → Measure (Ω n))
    (W : (n : ℕ) → Ω n → ℝ → ι → ℝ)
    (Q : ProbabilityMeasure (LimitPaths H ι)) (K : ℝ → ι → ℝ → ι → ℝ) : Prop where
  mixed : ∀ (k : ℕ) (t : Fin k → ClockInterval H) (c : Fin k → ι),
    (∀ n, Integrable (fun ω => coordinateProduct t c (W n ω)) (P n)) ∧
    Integrable (fun w => coordinateProduct t c (pathValue w)) Q.toMeasure ∧
    Tendsto (fun n => ∫ ω, coordinateProduct t c (W n ω) ∂P n) atTop
      (𝓝 (∫ w, coordinateProduct t c (pathValue w) ∂Q.toMeasure))
  uniformMean : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H,
    ∀ c, |∫ ω, W n ω t c ∂P n| < ε
  uniformCov : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H,
    ∀ i j, |covEntry (P n) (W n) s i t j - K s i t j| < ε

theorem evaluationMoments_of_moving_product_clt
    (hb : ∀ n ω, BddAbove (range fun s : ClockInterval H => ‖W n ω s‖))
    (hrow : ∀ j : ℕ, ∃ B : ℝ, ∀ n,
      Integrable (fun ω => pathSup H (W n ω) ^ j) (P n) ∧
      (∫ ω, pathSup H (W n ω) ^ j ∂P n) ≤ B)
    (hfin : ∀ j : ℕ, Integrable (fun w => pathSup H (pathValue w) ^ j) Q.toMeasure)
    (hd : ∀ (k : ℕ) (φ : ℕ → ℕ), StrictMono φ → ∀ (c : Fin k → ι)
      (t : ℕ → Fin k → ClockInterval H) (u : Fin k → ClockInterval H), Tendsto t atTop (𝓝 u) →
      TendstoInDistribution (fun n ω => coordinateProduct (t n) c (W (φ n) ω)) atTop
        (fun w => coordinateProduct u c (pathValue w)) (fun n => P (φ n)) Q.toMeasure)
    (hz : ∀ (t : ClockInterval H) j, (∫ w, pathValue w t j ∂Q.toMeasure) = 0)
    {K : ℝ → ι → ℝ → ι → ℝ}
    (hc : ∀ (s t : ClockInterval H) i j, covEntry Q.toMeasure pathValue s i t j = K s i t j) :
    EvaluationMoments H P W Q K := by
  have hm (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t : ClockInterval H,
      ∀ c, |∫ ω, W n ω t c ∂P n| < ε := by
    filter_upwards [uniform_mixed_moments_of_product_clt hb hrow hfin (hd 1) hε] with n hn t c
    simpa [coordinateProduct,hz] using hn (fun _ => c) (fun _ => t)
  refine ⟨fun k t c => mixed_moments_of_product_clt hb hrow hfin c (fun _ => t) t
    (hd k id strictMono_id c (fun _ => t) t tendsto_const_nhds),hm,?_⟩
  intro ε hε
  filter_upwards [hm (ε/2) (half_pos hε),hm 1 zero_lt_one,
    uniform_mixed_moments_of_product_clt hb hrow hfin (hd 2) (half_pos hε)]
    with n hm₁ hm₂ hn s t i j
  have hst : |(∫ ω, W n ω s i * W n ω t j ∂P n) -
      (∫ w, pathValue w s i * pathValue w t j ∂Q.toMeasure)| < ε/2 := by
    simpa [coordinateProduct,Fin.prod_univ_two] using hn ![i,j] ![s,t]
  have hmul : |(∫ ω, W n ω s i ∂P n) * (∫ ω, W n ω t j ∂P n)| < ε/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hm₂ t j).le).trans_lt (hm₁ s i)
  rw [← hc s t i j,covEntry,covEntry,hz,zero_mul,sub_zero,sub_right_comm]
  exact (abs_sub _ _).trans_lt (by linarith)

variable {d m l a : ℕ}

/-- Centering under a concrete common path law follows from its one-dimensional
Gaussian projections, including projections of variance zero. -/
theorem integral_pathValue_recordCut_eq_zero (M : Model d) (F : Tests M m l)
    (i : Fin a → Fin m ⊕ Fin l) (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hL : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a),
      (Q.map (pathEvaluation t j)).toMeasure =
        multivariateGaussian 0 (recordCutCovMatrix M F t (i ∘ j)))
    (t : ClockInterval H) (j : Fin a) : (∫ w, pathValue w t j ∂Q.toMeasure) = 0 := by
  have h := (gaussian_linear_of_recordCut_evaluations M F i Q hL
    (fun _ : Fin 1 => t) (fun _ => j) (fun _ => 1)).2
  simp only [Fin.sum_univ_one,one_mul] at h
  have hm : Measurable (fun w : LimitPaths H (Fin a) => w t j) :=
    (show Continuous (fun w : LimitPaths H (Fin a) => w t j) from
      (continuous_apply j).comp (continuous_eval_const t)).measurable
  simp only [pathValue,dite_eq_left t.2]
  have he := integral_id_gaussianReal (μ := 0)
    (v := (limitCov M F t (recordCutCoord (i j)) t (recordCutCoord (i j))).toNNReal)
  rw [← h, integral_map hm.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable] at he
  exact he

set_option maxHeartbeats 600000 in
/-- All evaluation moment clauses for both actual projected paths under
the same witness returned by recordCutPolygonPath_clt. -/
theorem recordCut_evaluationMoments (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : TendstoInDistribution (fun n ω => ContinuousMap.pi (fun j =>
      recordCutPolygonPath M F n H (i j) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure)
    (hL : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a),
      (Q.map (pathEvaluation t j)).toMeasure =
        multivariateGaussian 0 (recordCutCovMatrix M F t (i ∘ j))) :
    let W := fun n (ω : Noise M.toSamplerData n) s j => fluctuation M F n ω s (recordCutCoord (i j))
    let V := fun n (ω : Noise M.toSamplerData n) s j =>
      polygon H (n+2) (fluctuation M F n ω) s (recordCutCoord (i j))
    let K := fun s u t v => limitCov M F s (recordCutCoord (i u)) t (recordCutCoord (i v))
    EvaluationMoments H (runLaw M.toSamplerData) W Q K ∧
      EvaluationMoments H (runLaw M.toSamplerData) V Q K := by
  intro W V K
  have hfin j := (recordCut_pathSup_moments M F hH i Q hQ j).1
  have hz := integral_pathValue_recordCut_eq_zero M F i Q hL
  have hc := covEntry_of_recordCut_evaluations M F i Q hL
  have hb n (ω : Noise M.toSamplerData n) :
      BddAbove (range fun s : ClockInterval H => ‖V n ω s‖) := by
    let x := ContinuousMap.pi (fun j => recordCutPolygonPath M F n H (i j) ω)
    exact ⟨‖x‖,forall_mem_range.mpr fun s => x.norm_coe_le_norm s⟩
  have hr := recordCut_pathSup_integral_pow M F hH i
  exact ⟨evaluationMoments_of_moving_product_clt (W := W) (P := runLaw M.toSamplerData) (K := K) (Q := Q) (recordCut_raw_bddAbove M F H i)
    (fun j => ⟨_,fun n => ((hr j).choose_spec n).1⟩) hfin
    (fun _ φ hφ c t u ht => (recordCut_moving_product_clt M F hH i Q hQ φ hφ c t u ht).1) hz hc,
    evaluationMoments_of_moving_product_clt (W := V) (P := runLaw M.toSamplerData) (K := K) (Q := Q) hb
      (fun j => ⟨_,fun n => ((hr j).choose_spec n).2⟩) hfin
      (fun _ φ hφ c t u ht => (recordCut_moving_product_clt M F hH i Q hQ φ hφ c t u ht).2) hz hc⟩

end NestedSampling
