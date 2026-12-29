module

public import ParticleLateTransfer
import all InitialPathCLT

/-! # Scalar limits for late approximations

The fixed-time approximants converge in law, mean and L² norm.
A metric comparison will identify the limits of the means, norms
and characteristic functions for a late statistic.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking

theorem late_limits {E : Type*} [MetricSpace E] [CompleteSpace E]
    {X : ℕ → E} {Z : ℕ → ℕ → E} {u : ℕ → E}
    (hZ : ∀ l, Tendsto (Z l) atTop (𝓝 (u l)))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ᶠ n in atTop, dist (X n) (Z l n) ≤ ε) :
    ∃ t, Tendsto X atTop (𝓝 t) ∧ Tendsto u atTop (𝓝 t) := by
  have hc : CauchySeq X := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have h4 : 0 < ε/4 := by positivity
    obtain ⟨l,hl⟩ := (hclose _ h4).exists
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.and (Metric.tendsto_nhds.mp (hZ l) _ h4))
    refine ⟨N,fun m hm n hn => ?_⟩
    have h' (i) (hi : N ≤ i) : dist (X i) (u l) < ε/2 :=
      (dist_triangle _ (Z l i) _).trans_lt (by linarith only [(hN i hi).1,(hN i hi).2])
    exact (dist_triangle_right _ _ (u l)).trans_lt (by linarith only [h' m hm,h' n hn])
  obtain ⟨t,ht⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨t,ht,Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  filter_upwards [hclose _ (half_pos hε)] with l hl
  rw [dist_comm]
  exact (le_of_tendsto (ht.dist (hZ l)) hl).trans_lt (half_lt_self hε)

theorem late_limit {E : Type*} [MetricSpace E] [CompleteSpace E]
    {X : ℕ → E} {Z : ℕ → ℕ → E} {u : ℕ → E} {t : E}
    (hZ : ∀ l, Tendsto (Z l) atTop (𝓝 (u l)))
    (hu : Tendsto u atTop (𝓝 t))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ᶠ n in atTop, dist (X n) (Z l n) ≤ ε) :
    Tendsto X atTop (𝓝 t) := by
  obtain ⟨a,hx,ha⟩ := late_limits hZ hclose
  rwa [← tendsto_nhds_unique ha hu]

variable {d : ℕ} {M : Model d} {f : Point d → ℝ} {B : ℝ}

theorem fixedTotal_law (S : RefreshSchedule M) (hrev : S.Reversible)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) (l : ℕ) :
    let X := fun n ω => Real.sqrt (population n) * (totalAt S l f n ω - ∫ x, f x ∂M.prior)
    let v := scheduledTotalVariance S l f
    0 ≤ v ∧
    TendstoInDistribution X atTop id (runLaw M.toSamplerData) (gaussianReal 0 v.toNNReal) ∧
    (∀ n, MemLp (X n) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => ∫ ω, X n ω ∂runLaw M.toSamplerData n) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (X n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 (Real.sqrt v)) := by
  intro X v
  let q : Report d l := Report.total ⟨l,Nat.cast_nonneg _,le_rfl⟩ f hf ⟨B,bf⟩
  let Q : Fin 1 → Report d l := fun _ => q
  obtain ⟨hp,hd,_⟩ := jointCLT S hrev (Nat.cast_nonneg l) Q
  let K := reportCov S Q
  have he : 0 ≤ K 0 0 ∧ (multivariateGaussian 0 K).map (fun z => z 0) =
      gaussianReal 0 (K 0 0).toNNReal := by
    simpa only [Fin.sum_univ_one,one_mul] using
      gaussian_initial_linear_form hp (fun _ : Fin 1 => 0) (fun _ => 1)
  have hv := hd.continuous_comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  refine ⟨he.1,⟨hv.forall_aemeasurable,aemeasurable_id,?_⟩,reportValue_memLp_two S hrev q,
    reportValue_mean S hrev q,?_⟩
  · convert! hv.tendsto using 2
    have hmap : (multivariateGaussian 0 K).map
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ∘ id) =
        gaussianReal 0 v.toNNReal := he.2
    unfold K at hmap
    simp only [Measure.map_id,hmap]
  · refine (reportValue_second_moment S hrev q q).sqrt.congr fun n => ?_
    simp_rw [← sq,← lpNorm_two_sq_eq_integral_sq _ (measurable_reportValue S q n),
      Real.sqrt_sq lpNorm_nonneg]
    rfl

end ParticleReview.Shrinking
