module

public import ParticleGateSupports

/-! # Separation for the actual fit on three independent labels

For each fixed finite menu, the normalized variance of two independent
labels almost surely avoids its finite set of representable entries.
Apply this to each possible pair before choosing which label to delete.
The resulting event works simultaneously for every rank and order. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Gate.Supports
open Menu Mix.Covariance

variable {τ : ℝ} (hτ : 0 < τ)

theorem memLp_x : MemLp x 2 unitDraw := by
  apply MemLp.of_bound measurable_x.aestronglyMeasurable 2
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with a ha
  unfold x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  nlinarith [ha.1,ha.2]

/-- Both the fitting feature and the displacement coordinate are 2a². -/
def fitted (b t : ℝ) : Shape :=
  shape hτ fun i => (features x (fun _ => 0) i b + features x (fun _ => 0) i t) / 2

theorem fitted_first (b t : ℝ) :
    (fitted hτ b t 0 : ℝ) =
      ((x b - x t)^2 / 4) / (τ + (x b - x t)^2 / 4) := by
  let m := fun i => (features x (fun _ => 0) i b + features x (fun _ => 0) i t) / 2
  have hx : diagX m = (x b - x t)^2 / 4 := by
    change (x b ^ 2 + x t ^ 2) / 2 - ((x b + x t) / 2) ^ 2 = _
    ring
  have hy : diagY m = 0 := by norm_num [diagY,m,features]
  have hc : cross m = 0 := by norm_num [cross,m,features]
  have hv : Valid m := by
    intro u v
    rw [covForm,hx,hy,hc]
    simp only [zero_mul,mul_zero,add_zero]
    positivity
  change (shape hτ m 0 : ℝ) = _
  rw [(hv.entries hτ).1]
  change diagX m / (τ + (diagX m + diagY m)) = _
  rw [hx,hy,add_zero]

theorem physical_fitted (z : ℝ → ℝ) (X : Label 1 → ℝ) (o : OrderCode 1) :
    shape hτ (fun j => physicalMean z (features x (fun _ => 0) j) X o) =
      fitted hτ (X ((victimRank z X o).succAbove 0)) (X ((victimRank z X o).succAbove 1)) := by
  unfold fitted
  congr 1
  funext j
  unfold physicalMean
  rw [Nat.cast_one]
  change (∑ i : Fin 2, features x (fun _ => 0) j (X ((victimRank z X o).succAbove i))) /
    ((1:ℝ)+1) = _
  rw [Fin.sum_univ_two,show (1:ℝ)+1 = 2 by norm_num]

/-- Fixing one coordinate and the first diagonal entry leaves at most
two possible feature values for the second label. -/
theorem fiber_finite (b c : ℝ) :
    {t | t ∈ Ioo (0:ℝ) 1 ∧ (fitted hτ b t 0 : ℝ) = c}.Finite := by
  let S := {t | t ∈ Ioo (0:ℝ) 1 ∧ (fitted hτ b t 0 : ℝ) = c}
  by_cases hs : S.Nonempty
  · obtain ⟨u,hu⟩ := hs
    refine Set.Finite.of_injOn (f := x) (t := {x u,2*x b - x u}) ?_ ?_ (by simp)
    · intro t ht
      have he : (fitted hτ b t 0 : ℝ) = (fitted hτ b u 0 : ℝ) := ht.2.trans hu.2.symm
      rw [fitted_first,fitted_first,div_eq_div_iff (by positivity) (by positivity)] at he
      have hd : (x b - x t)^2 = (x b - x u)^2 := by
        apply mul_left_cancel₀ hτ.ne'
        linarith only [he]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with h | h
      · exact Or.inl (by linarith only [h])
      · exact Or.inr (show x t = 2*x b - x u by linarith only [h])
    · intro s hs t ht he
      apply (sq_eq_sq₀ hs.1.1.le ht.1.1.le).mp
      unfold x at he
      linarith only [he]
  · change S.Finite
    rw [Set.not_nonempty_iff_eq_empty.mp hs]
    exact finite_empty

variable {ι : Type*} [Fintype ι] (K : ι → Kernel ℝ ℝ)

/-- For any fixed first label only finitely many second labels in
the support can give a proposal in the finite cone. -/
theorem possible_second_finite (b : ℝ) :
    {t | t ∈ Ioo (0:ℝ) 1 ∧ (fitted hτ b t 0 : ℝ) ∈ possible K}.Finite := by
  refine ((possible_finite K).biUnion (t := fun c =>
    {t | t ∈ Ioo (0:ℝ) 1 ∧ (fitted hτ b t 0 : ℝ) = c}) (fun c _ => fiber_finite hτ b c)).subset ?_
  intro t ht
  exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨ht.2,ht.1,rfl⟩⟩

theorem no_finite_mixture :
    ¬ ∀ t ∈ Ioo (1/2:ℝ) 1, Represented K (fitted hτ (1/4) t) := by
  intro h
  apply Ioo_infinite (by norm_num : (1/2:ℝ) < 1)
  exact (possible_second_finite hτ K (1/4)).subset fun t ht =>
    ⟨⟨by linarith [ht.1],ht.2⟩,_,rfl,h t ht⟩

theorem pair_avoids :
    ∀ᵐ w ∂unitDraw.prod unitDraw, (fitted hτ w.1 w.2 0 : ℝ) ∉ possible K := by
  have hm : Measurable (fun w : ℝ × ℝ => (fitted hτ w.1 w.2 0 : ℝ)) := by
    simp_rw [fitted_first]
    unfold x
    fun_prop
  refine (Measure.ae_prod_iff_ae_ae (hm (possible_finite K).measurableSet).compl).mpr ?_
  refine ae_of_all _ fun b => ?_
  let : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  have hn := (possible_second_finite hτ K b).measure_zero unitDraw
  have ha := measure_eq_zero_iff_ae_notMem.mp hn
  have hu : ∀ᵐ t ∂unitDraw, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  exact (hu.and ha).mono fun _ ht he => ht.2 ⟨ht.1,he⟩

/-- For almost every iid initial cloud of three labels this menu fails,
whatever the rank or tie order. The coefficients may be selected after
both the cloud and the order have been observed. Even equality of the
attempted kernel merely almost everywhere in the seed is impossible. -/
theorem no_cloud_mixture :
    ∀ᵐ X ∂Measure.pi (fun _ : Label 1 => unitDraw), ∀ (z : ℝ → ℝ) (o : OrderCode 1),
      ¬ Represented K (shape hτ (fun j =>
        physicalMean z (features x (fun _ => 0) j) X o)) := by
  have ha (i : Label 1) :
      ∀ᵐ X ∂Measure.pi (fun _ : Label 1 => unitDraw),
        (fitted hτ (X (i.succAbove 0)) (X (i.succAbove 1)) 0 : ℝ) ∉ possible K := by
    have hp := (measurePreserving_finTwoArrow unitDraw).comp
      (measurePreserving_snd.comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (2+1) => unitDraw) i))
    exact hp.quasiMeasurePreserving.ae (pair_avoids hτ K)
  filter_upwards [ae_all_iff.mpr ha] with X hX
  intro z o
  rw [physical_fitted]
  exact fun h => hX (victimRank z X o) ⟨_,rfl,h⟩

end ParticleReview.Gate.Supports
