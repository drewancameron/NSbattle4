module

public import ParticleProductRule

/-! # E1. Marked covariance by parent and child responses

Both orders appear in the covariance. Reversibility is used factor by factor
to preserve the live mean. It does not imply that the ordered product acts
as a self-adjoint operator. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {f g A B : Point d → ℝ} {b c s C D : ℝ}

/-- Sum of the two stationary parent-child covariances at one live time. -/
def splitCov (s : ℝ) (A B : Point d → ℝ) : ℝ :=
  testCov (fluidLiveMean M s) A (refreshProduct M S.moves (r s) B) +
  testCov (fluidLiveMean M s) B (refreshProduct M S.moves (r s) A)

private theorem fluid_pair (zA : ∀ x, r s ≤ M.mass x → A x = 0)
    (B : Point d → ℝ) :
    fluidLiveMean M s (fun x => A x * B x) =
      Real.exp s * ∫ x, A x * B x ∂M.prior := by
  have he : cutTest M (r s) (fun x => A x * B x) = (fun x => A x * B x) := by
    funext x
    unfold cutTest
    split
    · rfl
    · rw [zA x (le_of_not_gt ‹_›),zero_mul]
  rw [fluidLiveMean,he,div_eq_inv_mul,r,Real.exp_neg,inv_inv]

private theorem step_pair (zA : ∀ x, r s ≤ M.mass x → A x = 0)
    (B : Point d → ℝ) :
    fluidLiveMean M s (fun x => A x * refreshProduct M S.moves (r s) B x) =
      Real.exp s * ∫ x, A x * supportedStep S s B x ∂M.prior := by
  rw [fluid_pair zA]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [supportedStep,cutTest]
  split
  · rfl
  · rw [zA x (le_of_not_gt ‹_›),zero_mul,zero_mul]

private theorem integral_pairDerivative (hrev : S.Reversible)
    (zA : ∀ x, r s ≤ M.mass x → A x = 0) (zB : ∀ x, r s ≤ M.mass x → B x = 0)
    (hA : Measurable A) (hB : Measurable B) (bA : ∀ x, |A x| ≤ C) (bB : ∀ x, |B x| ≤ D) :
    (∫ x, pairDerivative S s A B x ∂M.prior) =
      testCov (fluidLiveMean M s) A B - splitCov S s A B -
      fluidLiveMean M s A * fluidLiveMean M s B := by
  have h₁ : MemLp A 2 M.prior := .of_bound hA.aestronglyMeasurable C (ae_of_all _ bA)
  have h₂ : MemLp B 2 M.prior := .of_bound hB.aestronglyMeasurable D (ae_of_all _ bB)
  have hstep {F : Point d → ℝ} {R : ℝ} (hf : Measurable F) (bf : ∀ x, |F x| ≤ R) :
      MemLp (supportedStep S s F) 2 M.prior := by
    have hm : Measurable (supportedStep S s F) :=
      Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
        (measurable_refreshProduct M S.moves S.markov_moves (r s) hf) measurable_const
    exact .of_bound hm.aestronglyMeasurable R (ae_of_all _ (abs_supportedStep_le S s bf))
  have hAB : Integrable (fun x => A x * B x) M.prior := h₁.integrable_mul h₂
  have hAF : Integrable (fun x => A x * supportedStep S s B x) M.prior :=
    h₁.integrable_mul (hstep hB bB)
  have hBF : Integrable (fun x => B x * supportedStep S s A x) M.prior :=
    h₂.integrable_mul (hstep hA bA)
  have hsub : Integrable (fun x => A x * B x - A x * supportedStep S s B x) M.prior :=
    hAB.sub hAF
  unfold pairDerivative splitCov testCov
  rw [integral_const_mul, integral_sub hsub hBF, integral_sub hAB hAF,
    fluidLiveMean_refreshProduct M S.moves S.markov_moves (S.reversible_moves hrev) s hB bB,
    fluidLiveMean_refreshProduct M S.moves S.markov_moves (S.reversible_moves hrev) s hA bA,
    step_pair S zA B, step_pair S zB A, fluid_pair zA B]
  ring

private theorem covariance_algebra {K E D : ℝ → ℝ} {m : ℝ}
    (hb : 0 ≤ b) (hK : IntegrableOn K (Ioo 0 b)) (hD : IntegrableOn D (Ioo 0 b))
    (he : ∀ s ∈ Ioo 0 b, D s = K s - E s - m)
    (hi : (∫ s in Ioo 0 b, D s) = K b - K 0) :
    IntegrableOn E (Ioo 0 b) ∧
    K 0 + (∫ s in Ioo 0 b, K s) = K b + b*m + ∫ s in Ioo 0 b, E s := by
  have hc : IntegrableOn (fun _ => m) (Ioo 0 b) := integrableOn_const (by simp)
  have hsub : IntegrableOn (fun s => K s - D s) (Ioo 0 b) := hK.sub hD
  have he' : EqOn E (fun s => K s - D s - m) (Ioo 0 b) := by
    intro s hs
    dsimp only
    linarith [he s hs]
  refine ⟨(hsub.sub hc).congr_fun he'.symm measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo he', integral_sub hsub hc, integral_sub hK hD,
    setIntegral_const, Real.volume_real_Ioo_of_le hb, smul_eq_mul, hi]
  ring

private theorem fluid_zero (M : Model d) : fluidLiveMean M 0 = fun w => ∫ x, w x ∂M.prior := by
  funext w
  have he (x) : M.mass x < r 0 := by simpa [r] using M.mass_lt_one x
  simp only [fluidLiveMean,cutTest,ite_eq_left (he _)]
  simp [r]

private theorem response_bb (hs : 0 ≤ s) (hsb : s ≤ b)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    EvidenceBounds.BB (refreshBackward M S.moves s b f) :=
  ⟨(refreshBackwardRegular_of_model M S.moves S.markov_moves b f hf ⟨C,bf⟩ s b hs hsb le_rfl).1,
    _, S.abs_backward_le_exp hs hsb bf⟩

/-- Integrated differential identity for the uncentered pair. -/
private theorem integrated_pair (hb : 0 ≤ b) (hbc : b ≤ c)
    (zf : ∀ x, r b ≤ M.mass x → f x = 0) (zg : ∀ x, r c ≤ M.mass x → g x = 0)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    let U s := refreshBackward M S.moves s b f
    let V s := refreshBackward M S.moves s c g
    let L s := ∫ x, pairDerivative S s (U s) (V s) x ∂M.prior
    IntegrableOn L (Ioo 0 b) ∧ (∫ s in Ioo 0 b, L s) =
      fluidLiveMean M b (fun x => U b x * V b x) -
      fluidLiveMean M 0 (fun x => U 0 x * V 0 x) := by
  intro U V L
  have hi := integrable_pairDerivative S hb hbc hf hg bf bg
  have hi' : Integrable (Function.uncurry (fun s => pairDerivative S s (U s) (V s)))
      ((volume.restrict (Ioo 0 b)).prod M.prior) := hi
  refine ⟨hi.integral_prod_left, ?_⟩
  have hUV (s : ℝ) (hs : s ∈ Icc 0 b) : Integrable (fun x => U s x * V s x) M.prior := by
    obtain ⟨hU,_,bu⟩ := response_bb S hs.1 hs.2 hf bf
    obtain ⟨hV,_,bv⟩ := response_bb S hs.1 (hs.2.trans hbc) hg bg
    have hU₂ : MemLp (U s) 2 M.prior := .of_bound hU.aestronglyMeasurable _ (ae_of_all _ bu)
    have hV₂ : MemLp (V s) 2 M.prior := .of_bound hV.aestronglyMeasurable _ (ae_of_all _ bv)
    exact hU₂.integrable_mul hV₂
  unfold L
  rw [integral_integral_swap hi', fluid_pair (backward_eq_zero_of_mass_ge S hb le_rfl zf),
    fluid_zero, ← integral_const_mul, ← integral_sub ((hUV b ⟨hb,le_rfl⟩).const_mul _)
      (hUV 0 ⟨le_rfl,hb⟩)]
  exact integral_congr_ae (ae_of_all _ (backward_product_rule S hb hbc zf zg hf hg bf bg))

/-- E1 on supported terminal tests. The two products in the split integrand
are kept in their original factor order. -/
theorem backward_covariance_split (hrev : S.Reversible) (hb : 0 ≤ b) (hbc : b ≤ c)
    (zf : ∀ x, r b ≤ M.mass x → f x = 0) (zg : ∀ x, r c ≤ M.mass x → g x = 0)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    let U s := refreshBackward M S.moves s b f
    let V s := refreshBackward M S.moves s c g
    IntegrableOn (fun s => splitCov S s (U s) (V s)) (Ioo 0 b) ∧
    refreshXiCov M S.moves b f c g =
      testCov (fluidLiveMean M b) f (V b) +
        b * (fluidLiveMean M b f * fluidLiveMean M c g) +
          ∫ s in Ioo 0 b, splitCov S s (U s) (V s) := by
  intro U V
  let K s := testCov (fluidLiveMean M s) (U s) (V s)
  let E s := splitCov S s (U s) (V s)
  let L s := ∫ x, pairDerivative S s (U s) (V s) x ∂M.prior
  let m := fluidLiveMean M b f * fluidLiveMean M c g
  have hK : IntegrableOn K (Ioo 0 b) := by
    simpa only [min_eq_left hbc] using
      refreshBackwardBirthCov_integrableOn M S.moves S.markov_moves hb (hb.trans hbc)
        hf hg ⟨_,bf⟩ ⟨_,bg⟩
  obtain ⟨hL,hi⟩ := integrated_pair S hb hbc zf zg hf hg bf bg
  have hU s (hs : s ∈ Icc 0 b) : fluidLiveMean M s (U s) = fluidLiveMean M b f :=
    fluidLiveMean_backward_supported S hrev hs.1 hs.2 zf hf bf
  have hV s (hs : s ∈ Icc 0 b) : fluidLiveMean M s (V s) = fluidLiveMean M c g :=
    fluidLiveMean_backward_supported S hrev hs.1 (hs.2.trans hbc) zg hg bg
  have hD s (hs : s ∈ Ioo 0 b) : L s = K s - E s - m := by
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨hA,_,bA⟩ := response_bb S hs.1.le hs.2.le hf bf
    obtain ⟨hB,_,bB⟩ := response_bb S hs.1.le (hs.2.le.trans hbc) hg bg
    have h := integral_pairDerivative S hrev
      (backward_eq_zero_of_mass_ge S hs.1.le hs.2.le zf)
      (backward_eq_zero_of_mass_ge S hs.1.le (hs.2.le.trans hbc) zg)
      hA hB bA bB
    change L s = K s - E s - fluidLiveMean M s (U s) * fluidLiveMean M s (V s) at h
    rw [hU s hs',hV s hs'] at h
    exact h
  have hpair : (∫ s in Ioo 0 b, L s) = K b - K 0 := by
    rw [hi]
    unfold K testCov
    rw [hU b ⟨hb,le_rfl⟩, hV b ⟨hb,le_rfl⟩, hU 0 ⟨le_rfl,hb⟩, hV 0 ⟨le_rfl,hb⟩]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  obtain ⟨hE,hres⟩ := covariance_algebra hb hK hL hD hpair
  have h₀ : K 0 = testCov (fun w => ∫ x, w x ∂M.prior) (U 0) (V 0) := by
    unfold K
    rw [fluid_zero]
  have hterm : K b = testCov (fluidLiveMean M b) f (V b) := by
    unfold K U
    rw [refreshBackward_eq_of_le M S.moves le_rfl]
  rw [h₀,hterm] at hres
  rw [refreshXiCov, min_eq_left hbc]
  exact ⟨hE,hres⟩

private theorem mark_cut (M : Model d) (b : ℝ) (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    let F := cutTest M (r b) f
    (∀ x, r b ≤ M.mass x → F x = 0) ∧ Measurable F ∧ ∀ x, |F x| ≤ C := by
  refine ⟨fun _ hx => ite_eq_right (not_lt.mpr hx), Measurable.ite
    (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const, fun x => ?_⟩
  unfold cutTest
  split
  · exact bf x
  · simpa using (abs_nonneg _).trans (bf x)

private theorem mean_cut (M : Model d) (b : ℝ) (f : Point d → ℝ) :
    fluidLiveMean M b (cutTest M (r b) f) = fluidLiveMean M b f := by
  unfold fluidLiveMean
  congr 1
  apply integral_congr_ae (ae_of_all _ _)
  intro x
  by_cases h : M.mass x < r b <;> simp [cutTest,h]

private theorem cov_cut_left (M : Model d) (b : ℝ) (f g : Point d → ℝ) :
    testCov (fluidLiveMean M b) (cutTest M (r b) f) g = testCov (fluidLiveMean M b) f g := by
  rw [testCov,testCov,mean_cut]
  congr 1
  unfold fluidLiveMean
  congr 1
  apply integral_congr_ae (ae_of_all _ _)
  intro x
  by_cases h : M.mass x < r b <;> simp [cutTest,h]

/-- E1 for external levels and arbitrary bounded Borel marks. The earlier
terminal mark is paired with the later response at the earlier time. -/
theorem marked_covariance_split (hrev : S.Reversible) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    let F := cutTest M (r b) f
    let G := cutTest M (r c) g
    let U s := refreshBackward M S.moves s b F
    let V s := refreshBackward M S.moves s c G
    IntegrableOn (fun s => splitCov S s (U s) (V s)) (Ioo 0 b) ∧
    refreshXiCov M S.moves b F c G =
      testCov (fluidLiveMean M b) f (V b) +
        b * (fluidLiveMean M b f * fluidLiveMean M c g) +
          ∫ s in Ioo 0 b, splitCov S s (U s) (V s) := by
  obtain ⟨zf,hF,bF⟩ := mark_cut M b hf bf
  obtain ⟨zg,hG,bG⟩ := mark_cut M c hg bg
  simpa only [mean_cut,cov_cut_left] using
    backward_covariance_split S hrev hb hbc zf zg hF hG bF bG

/-- The cut of one has the Poisson covariance plus the signed parent-child
integral, including at unequal times. No positivity hypothesis is imposed. -/
theorem clock_covariance_split (hrev : S.Reversible) (hb : 0 ≤ b) (hbc : b ≤ c) :
    let F := cutTest M (r b) (fun _ => 1)
    let G := cutTest M (r c) (fun _ => 1)
    let U s := refreshBackward M S.moves s b F
    let V s := refreshBackward M S.moves s c G
    refreshXiCov M S.moves b F c G =
      b + ∫ s in Ioo 0 b, splitCov S s (U s) (V s) := by
  have he (w : Point d → ℝ) : testCov (fluidLiveMean M b) (fun _ => 1) w = 0 := by
    simp [testCov,fluidLiveMean_one M hb]
  have hm : Measurable (fun _ : Point d => (1:ℝ)) := measurable_const
  have h := (marked_covariance_split S hrev hb hbc hm hm (fun _ => le_rfl) (fun _ => le_rfl)).2
  simpa only [he, fluidLiveMean_one M hb, fluidLiveMean_one M (hb.trans hbc), mul_one, zero_add]
    using h

/-- The two uncentered parent-child products that enter the family-pair
calculation. This is a deterministic target, independent of any genealogy. -/
def splitProduct (s : ℝ) (A B : Point d → ℝ) : ℝ :=
  fluidLiveMean M s (fun x => A x * refreshProduct M S.moves (r s) B x) +
  fluidLiveMean M s (fun x => B x * refreshProduct M S.moves (r s) A x)

private theorem splitProduct_eq (hrev : S.Reversible)
    (hA : EvidenceBounds.BB A) (hB : EvidenceBounds.BB B) :
    splitProduct S s A B = splitCov S s A B +
      2 * (fluidLiveMean M s A * fluidLiveMean M s B) := by
  unfold splitProduct splitCov testCov
  rw [fluidLiveMean_refreshProduct M S.moves S.markov_moves (S.reversible_moves hrev)
      s hA.meas hA.bound.choose_spec,
    fluidLiveMean_refreshProduct M S.moves S.markov_moves (S.reversible_moves hrev)
      s hB.meas hB.bound.choose_spec]
  ring

/-- G1 deterministic target as a sum of the terminal overlap and the
integrated split products. This identity does not assert consistency of the
empirical family statistic. -/
theorem family_target_split (hrev : S.Reversible) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    let F := cutTest M (r b) f
    let G := cutTest M (r c) g
    let U s := refreshBackward M S.moves s b F
    let V s := refreshBackward M S.moves s c G
    IntegrableOn (fun s => splitProduct S s (U s) (V s)) (Ioo 0 b) ∧
    refreshXiCov M S.moves b F c G + (1 + b) * (fluidLiveMean M b f * fluidLiveMean M c g) =
      fluidLiveMean M b (fun x => f x * V b x) +
        ∫ s in Ioo 0 b, splitProduct S s (U s) (V s) := by
  intro F G U V
  let m := fluidLiveMean M b f * fluidLiveMean M c g
  obtain ⟨_,hF,bF⟩ := mark_cut M b hf bf
  obtain ⟨_,hG,bG⟩ := mark_cut M c hg bg
  obtain ⟨hI,he⟩ := marked_covariance_split S hrev hb hbc hf hg bf bg
  have h₁ : IntegrableOn (fun s => splitCov S s (U s) (V s)) (Ioo 0 b) := hI
  have h₂ : IntegrableOn (fun _ => 2 * m) (Ioo 0 b) := integrableOn_const (by simp)
  have hprod : EqOn (fun s => splitProduct S s (U s) (V s))
      (fun s => splitCov S s (U s) (V s) + 2 * m) (Ioo 0 b) := by
    intro s hs
    dsimp only
    rw [splitProduct_eq S hrev (response_bb S hs.1.le hs.2.le hF bF)
      (response_bb S hs.1.le (hs.2.le.trans hbc) hG bG)]
    have hu : fluidLiveMean M s (U s) = fluidLiveMean M b f :=
      fluidLiveMean_backward_cut S hrev hs.1.le hs.2.le hf bf
    have hv : fluidLiveMean M s (V s) = fluidLiveMean M c g :=
      fluidLiveMean_backward_cut S hrev hs.1.le (hs.2.le.trans hbc) hg bg
    rw [hu,hv]
  refine ⟨(h₁.add h₂).congr_fun hprod.symm measurableSet_Ioo, ?_⟩
  have hv : fluidLiveMean M b (V b) = fluidLiveMean M c g :=
    fluidLiveMean_backward_cut S hrev hb hbc hg bg
  rw [setIntegral_congr_fun measurableSet_Ioo hprod, integral_add h₁ h₂, setIntegral_const,
    Real.volume_real_Ioo_of_le hb, smul_eq_mul, he]
  change testCov (fluidLiveMean M b) f (V b) + b*m +
      (∫ s in Ioo 0 b, splitCov S s (U s) (V s)) + (1+b)*m = _
  rw [testCov,hv]
  unfold m
  ring

end ParticleReview
