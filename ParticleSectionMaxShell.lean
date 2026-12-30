module

public import ParticleSectionMaxIteration

/-! # Historical shell tails on a direct row with a maximal envelope

Use N² bins and one null bin outside the unit interval. No support
restriction is imposed on individual streams. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Real Set
namespace ParticleReview.Growing
open Pool Menu

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {ρ : Measure X} [IsProbabilityMeasure ρ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {F : ℝ → X → Ω → X}

omit [IsProbabilityMeasure ρ] in
private theorem rank_bins (hz : Measurable z) (hu : ρ.map z = unitDraw) (n : ℕ) :
    ∃ A : Option (Fin ((n+2)^2)) → Set X,
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, ρ.real (A i) ≤ (1/population n)^2) ∧
      ∀ a, ∃ i, {x | z x = a} ⊆ A i := by
  let m := (n+2)^2
  let V : Option (Fin m) → Set ℝ
    | none => (Ico 0 1)ᶜ
    | some i => Ico (i.val/(m:ℝ)) ((i.val+1)/(m:ℝ))
  have hv (i) : MeasurableSet (V i) := by
    cases i
    · exact measurableSet_Ico.compl
    · exact measurableSet_Ico
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  refine ⟨fun i => z ⁻¹' V i,fun i => hz (hv i),fun i => ?_,fun a => ?_⟩
  · rw [Measure.real_def,← Measure.map_apply hz (hv i),hu]
    change unitDraw.real (V i) ≤ _
    rw [unitDraw,measureReal_restrict_apply' measurableSet_Ioo]
    cases i with
    | none =>
      have he : V none ∩ Ioo 0 1 = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h => h.1 ⟨h.2.1.le,h.2.2⟩
      rw [he,measureReal_empty]
      positivity
    | some i =>
      have hfin : volume (V (some i)) ≠ ⊤ := by simp [V]
      refine (measureReal_mono inter_subset_left hfin).trans_eq ?_
      rw [show V (some i) = Ico (i.val/(m:ℝ)) ((i.val+1)/(m:ℝ)) from rfl,
        volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) hm.le),
        ← sub_div,add_sub_cancel_left,div_pow,one_pow]
      simp [m,population]
  · by_cases ha : a ∈ Ico (0:ℝ) 1
    · have hlt : a*m < m := by simpa using mul_lt_mul_of_pos_right ha.2 hm
      let i : Fin m := ⟨⌊a*m⌋₊,Nat.floor_lt (mul_nonneg ha.1 hm.le) |>.mpr hlt⟩
      refine ⟨some i,fun x hx => ?_⟩
      change z x ∈ Ico (i.val/(m:ℝ)) ((i.val+1)/(m:ℝ))
      rw [show z x = a from hx]
      exact ⟨(div_le_iff₀ hm).mpr (Nat.floor_le (mul_nonneg ha.1 hm.le)),
        (lt_div_iff₀ hm).mpr (Nat.lt_floor_add_one _)⟩
    · exact ⟨none,fun x hx => (show z x ∉ Ico (0:ℝ) 1 by rw [show z x = a from hx]; exact ha)⟩

/-- A single count tail for every shell at every event through k. -/
theorem historical_shell_tail (h : (ρ ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : ρ.map z = unitDraw)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (n k : ℕ) (b : ℝ) :
    (directLaw ρ μ n).real {ζ | ∃ j ≤ k, ∃ a : ℝ,
      b ≤ recordSum z ({x | z x = a}.indicator 1) (Slice.past z F j ζ)} ≤
      (population n ^ 2 + 1) * exp (2 - b / (1+2/(n+1:ℝ)*2)^k) := by
  obtain ⟨A,hA,ha,hcov⟩ := rank_bins hz hu n
  let g (i) : X → ℝ := (A i).indicator 1
  let K := (1+2/(n+1:ℝ)*2)^k
  have hK : 0 < K := by unfold K; positivity
  let T (i) (ζ : DirectNoise X Ω n) := exp (recordSum z (g i) (Slice.past z F k ζ) / K)
  let E (i) := {ζ | exp (b/K) ≤ T i ζ}
  have he (i) : (directLaw ρ μ n).real (E i) ≤ exp (2 - b/K) := by
    have hg : Measurable (g i) := measurable_const.indicator (hA i)
    have hm : Measurable (T i) := (((recordSum_measurable hz hg n k).comp
      (Slice.measurable_past hz hF n k)).div_const _).exp
    have hb (x) : g i x ≤ 1 := by simp [g,indicator]; split <;> simp
    have hi : Integrable (T i) (directLaw ρ μ n) :=
      .of_bound hm.aestronglyMeasurable (exp (((population n+k)*1)/K)) (ae_of_all _ fun ζ => by
        rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr (div_le_div_of_nonneg_right (recordSum_le z hb _) hK.le))
    rw [exp_sub,le_div_iff₀' (exp_pos _)]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
      hi (exp (b/K))).trans (recordExp_small_set ρ μ h hz hF hl n k (hA i) (ha i))
  refine (measureReal_mono (s₂ := ⋃ i, E i) ?_).trans ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum fun i _ => he i).trans_eq ?_))
  · rintro ζ ⟨j,hj,a,hb⟩
    obtain ⟨i,hi⟩ := hcov a
    have hg : 0 ≤ g i := Set.indicator_nonneg (fun _ _ => zero_le_one)
    have hmono : Monotone (fun l => recordSum z (g i) (Slice.past z F l ζ)) := by
      refine monotone_nat_of_le_succ fun l => ?_
      rw [recordSum_succ]
      exact le_add_of_nonneg_right (hg _)
    have hd (x) : ({y | z y = a}.indicator (1 : X → ℝ)) x ≤ g i x := by
      by_cases hx : x ∈ {y | z y = a}
      · rw [indicator_of_mem hx,show g i x = 1 from indicator_of_mem (hi hx) _]
        exact le_rfl
      · rw [indicator_of_notMem hx]
        exact hg x
    refine mem_iUnion.mpr ⟨i,exp_le_exp.mpr (div_le_div_of_nonneg_right
      (hb.trans (le_trans ?_ (hmono hj))) hK.le)⟩
    exact add_le_add (Finset.sum_le_sum fun _ _ => hd _) (Finset.sum_le_sum fun _ _ => hd _)
  · simp [K,population,nsmul_eq_mul]

omit [IsProbabilityMeasure μ] in
/-- The direct row may use a different pool size at each cut and seed,
or the exact conditional move. Both options have the same envelope. -/
theorem birthBound_of_sections
    (hz : Measurable z) (ha : ∀ x, ∀ᵐ w ∂D x, Q w {y | z y = z x} = 0)
    (hl : ∀ a x, z x ≤ a → ∀ (f : X → ℝ) (B : ℝ), Measurable f → (∀ y, |f y| ≤ B) →
      (∫ e, f (F a x e) ∂μ) = sectionStep D Q z a f x ∨
      ∃ m, (∫ e, f (F a x e) ∂μ) = step D Q m z a f x) :
    BirthBound μ D Q z F := by
  intro f B hf h0 hb a x hx
  obtain ⟨hs,hm⟩ := maxStep_dominates D Q hz hf h0 hb hx (fun he => he ▸ ha x)
  rcases hl a x hx f B hf hb with eq|⟨m,eq⟩
  · exact eq.trans_le hs
  · exact eq.trans_le (hm m)

/-- After absorbing the bin count the excess has an exponential tail. -/
theorem historical_shell_confidence (h : (ρ ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : ρ.map z = unitDraw)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (n k : ℕ) (t : ℝ) :
    (directLaw ρ μ n).real {ζ | ∃ j ≤ k, ∃ a : ℝ,
      (1+2/(n+1:ℝ)*2)^k * (2 + log (population n ^ 2 + 1) + t) ≤
        recordSum z ({x | z x = a}.indicator 1) (Slice.past z F j ζ)} ≤ exp (-t) := by
  refine (historical_shell_tail μ h hz hu hF hl n k _).trans_eq ?_
  rw [mul_div_cancel_left₀ _ (by positivity),
    ← exp_log (show 0 < population n ^ 2 + 1 by positivity), ← exp_add,
    log_exp]
  congr 1
  ring

end ParticleReview.Growing
