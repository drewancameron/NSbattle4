module

public import ParticleExcess

/-! # The deterministic raw family Gram target

In G1 step 5 the diagonal contribution is a raw product, both at
initialization and at each birth. Centering those two terms separately
explains the common-horizon correction. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t u C D : ℝ} {f g : Point d → ℝ}

theorem refreshXiCov_comm (t : ℝ) (f : Point d → ℝ) (u : ℝ) (g : Point d → ℝ) :
    refreshXiCov M S.moves t f u g = refreshXiCov M S.moves u g t f :=
  generalDrivingCov_comm M t (refreshBackward M S.moves 0 t f)
    (fun s => refreshBackward M S.moves s t f) u (refreshBackward M S.moves 0 u g)
    (fun s => refreshBackward M S.moves s u g)

private theorem cut_bb (M : Model d) (t : ℝ) (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    EvidenceBounds.BB (cutTest M (r t) f) := by
  refine ⟨Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    hf measurable_const, C, fun x => ?_⟩
  unfold cutTest
  split
  · exact bf x
  · simpa using (abs_nonneg _).trans (bf x)

private theorem initial_response_memLp (ht : 0 ≤ t) (hf : EvidenceBounds.BB f) :
    MemLp (refreshBackward M S.moves 0 t f) 2 M.prior := by
  have hm := (refreshBackwardRegular_of_model M S.moves S.markov_moves t f
    hf.meas hf.bound 0 t le_rfl ht le_rfl).1
  exact .of_bound hm.aestronglyMeasurable _
    (ae_of_all _ (S.abs_backward_le_exp le_rfl ht hf.bound.choose_spec))

private theorem prior_mean_cut (hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    (∫ x, refreshBackward M S.moves 0 t (cutTest M (r t) f) x ∂M.prior) =
      fluidLiveMean M t f := by
  have h0 (w : Point d → ℝ) : fluidLiveMean M 0 w = ∫ x, w x ∂M.prior := by
    have he (x) : M.mass x < r 0 := by simpa [r] using M.mass_lt_one x
    simp only [fluidLiveMean,cutTest,ite_eq_left (he _)]
    simp [r]
  rw [← fluidLiveMean_backward_cut S hrev le_rfl ht hf bf,h0]

/-- G1 step 5. The common birth interval ends at the smaller terminal
time, in either ordering. This is an identity between deterministic
quantities and includes integrability of both raw products. -/
theorem family_target_raw (hrev : S.Reversible) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    let F := cutTest M (r t) f
    let G := cutTest M (r u) g
    let U s := refreshBackward M S.moves s t F
    let V s := refreshBackward M S.moves s u G
    let P s := fluidLiveMean M s (fun x => U s x * V s x)
    Integrable (fun x => U 0 x * V 0 x) M.prior ∧
    IntegrableOn P (Ioo 0 (min t u)) ∧
    (∫ x, U 0 x * V 0 x ∂M.prior) + (∫ s in Ioo 0 (min t u), P s) =
      refreshXiCov M S.moves t F u G +
        (1 + min t u) * (fluidLiveMean M t f * fluidLiveMean M u g) := by
  intro F G U V P
  let K s := testCov (fluidLiveMean M s) (U s) (V s)
  let m := fluidLiveMean M t f * fluidLiveMean M u g
  have hF := cut_bb M t hf bf
  have hG := cut_bb M u hg bg
  have hK : IntegrableOn K (Ioo 0 (min t u)) :=
    refreshBackwardBirthCov_integrableOn M S.moves S.markov_moves ht hu
      hF.meas hG.meas hF.bound hG.bound
  have hc : IntegrableOn (fun _ => m) (Ioo 0 (min t u)) := integrableOn_const (by simp)
  have he : EqOn P (fun s => K s + m) (Ioo 0 (min t u)) := by
    intro s hs
    have hU : fluidLiveMean M s (U s) = fluidLiveMean M t f :=
      fluidLiveMean_backward_cut S hrev hs.1.le (hs.2.le.trans (min_le_left ..)) hf bf
    have hV : fluidLiveMean M s (V s) = fluidLiveMean M u g :=
      fluidLiveMean_backward_cut S hrev hs.1.le (hs.2.le.trans (min_le_right ..)) hg bg
    dsimp only [P,K,testCov,m]
    rw [hU,hV,sub_add_cancel]
  refine ⟨(initial_response_memLp S ht hF).integrable_mul (initial_response_memLp S hu hG),
    (hK.add hc).congr_fun he.symm measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_add hK hc, setIntegral_const,
    Real.volume_real_Ioo_of_le (le_min ht hu), smul_eq_mul, sub_zero]
  change _ = testCov (fun w => ∫ x, w x ∂M.prior) (U 0) (V 0) +
    (∫ s in Ioo 0 (min t u), K s) + (1 + min t u) * m
  have hU : (∫ x, U 0 x ∂M.prior) = fluidLiveMean M t f := prior_mean_cut S hrev ht hf bf
  have hV : (∫ x, V 0 x ∂M.prior) = fluidLiveMean M u g := prior_mean_cut S hrev hu hg bg
  rw [testCov,hU,hV]
  unfold m
  ring

end ParticleReview
