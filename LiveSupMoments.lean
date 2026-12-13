module

public import LocalPhysicalDriftLimit
public import MovingCutMeasurability

/-! # Original-row moments of the completed live path (G5.63–64) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

/-- The exact unshifted rank trim. All labels on the current shell occur in the
boundary term, including at the initial event. -/
theorem grid_unshifted_live_fluctuation (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) (f : Point d → ℝ) :
    let u := (j:ℝ)/population n
    let q := currentMass M n ω j
    sqrt (population n) * (liveMean M.toSamplerData n ω j f - fluidLiveMean M u f) =
      centeredRecord M n ω u (cutTest M q f) + sqrt (population n)*gridBoundaryMean M n ω j f +
      sqrt (population n)*(fluidRecordMean M u (cutTest M q f) - fluidLiveMean M u f) := by
  intro u q
  have hN : 0 < population n := by unfold population; positivity
  have heq : population n * u = j := by dsimp [u]; field_simp
  have he : recordAt M n ω u (cutTest M q f) = recordMean M n ω j (cutTest M q f) := by
    simp [recordAt, completed, heq]
  rw [centeredRecord,he,liveMean_eq_recordMean_cut_add_boundary M n ω j f]
  unfold gridBoundaryMean q
  ring

private theorem fluid_record_cut_strip_bound (M : Model d) (u q : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |fluidRecordMean M u (cutTest M q f) - fluidLiveMean M u f| ≤ exp u * B * |q-r u| := by
  let g := fun x => recordDensity M u x * f x
  have hB := (abs_nonneg _).trans (hb 0)
  have hρ : Measurable (recordDensity M u) := Measurable.ite
    (measurableSet_lt measurable_const M.measurable_mass)
    (measurable_const.min M.measurable_mass.inv) measurable_const
  have hg : Measurable g := hρ.mul hf
  have bg (x) : |g x| ≤ exp u * B := by
    dsimp only [g]
    rw [abs_mul]
    refine mul_le_mul ?_ (hb x) (abs_nonneg _) (exp_pos _).le
    unfold recordDensity
    split_ifs with h
    · exact (abs_of_nonneg (le_min (exp_pos _).le (inv_nonneg.mpr h.le))).trans_le (min_le_left ..)
    · exact (abs_of_pos (exp_pos _)).le
  have he (a) : fluidRecordMean M u (cutTest M a f) = ∫ x, cutTest M a g x ∂M.prior := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by by_cases h : M.mass x < a <;> simp [cutTest,h,g,recordDensity]
  let S := M.mass ⁻¹' Ico (min q (r u)) (max q (r u))
  have hmass : M.prior.real S ≤ |q-r u| := by
    unfold S
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Ico, M.map_mass,
      measureReal_restrict_apply measurableSet_Ico]
    apply (measureReal_mono inter_subset_left (by simp)).trans
    rw [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr min_le_max),max_sub_min_eq_abs,abs_sub_comm]
  rw [← fluidRecordMean_cutTest M u f,he,he]
  refine (abs_prior_cutTest_sub_le_strip M q (r u) hg bg).trans ((le_abs_self _).trans ?_)
  apply (norm_setIntegral_le_of_norm_le_const (μ := M.prior) (s := S) (f := fun x => |g x|)
    (C := exp u*B) (measure_lt_top _ _) (fun x _ => by simpa using bg x)).trans
  exact mul_le_mul_of_nonneg_left hmass (by positivity)

/-- G5.64 before taking suprema. The strict-cut record is evaluated at the
actual completed-event maximum; its physical boundary atom is counted separately. -/
theorem abs_live_fluctuation_le_unshifted_trim (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) {H s : ℝ} (hs : s ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let N := population n
    let j := completed n s
    let u := (j:ℝ)/N
    let q := currentMass M n ω j
    |sqrt N * (liveMean M.toSamplerData n ω j f - fluidLiveMean M s f)| ≤
      |centeredRecord M n ω u (cutTest M q f)| +
      B * (sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω +
        exp H * scaledCurrentCutoffGrid M n H ω + 2/sqrt N) := by
  intro N j u q
  have hN : 0 < N := by unfold N population; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1))
  have hj : j ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hN.le)
  have hmesh : s-u ≤ 1/N := by
    unfold u
    rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, mul_comm s]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  have hB := (abs_nonneg _).trans (hb 0)
  have hγ := (abs_live_boundary_le_record_atom M n ω j q hb).trans
    (mul_le_mul_of_nonneg_right (recordMean_le_historicalAtomMaximum M n _ ω
      (hj.trans (Nat.floor_le_ceil _)) q) hB)
  have hQ : sqrt N * |q-r u| ≤ scaledCurrentCutoffGrid M n H ω :=
    le_ciSup (f := fun i : Fin (completed n H + 1) =>
      sqrt N * |currentMass M n ω i - r ((i.val:ℝ)/N)|) (finite_range _).bddAbove
      ⟨j,Nat.lt_succ_of_le hj⟩
  have hcenter : sqrt N * |fluidRecordMean M u (cutTest M q f) - fluidLiveMean M u f| ≤
      B*(exp H*scaledCurrentCutoffGrid M n H ω) := by
    apply (mul_le_mul_of_nonneg_left (fluid_record_cut_strip_bound M u q hf hb) (sqrt_nonneg _)).trans
    rw [show sqrt N*(exp u*B*|q-r u|) = B*(exp u*(sqrt N*|q-r u|)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (exp_le_exp.mpr (hus.trans hs.2))
      hQ (by positivity) (exp_pos _).le) hB
  have hfluid : sqrt N * |fluidLiveMean M u f - fluidLiveMean M s f| ≤ 2*B/sqrt N :=
    (mul_le_mul_of_nonneg_left (abs_fluidLiveMean_time_sub_le M hu hus hf hb)
      (sqrt_nonneg _)).trans (grid_to_time N u s _ hN (by positivity) hmesh)
  rw [show sqrt N * (liveMean M.toSamplerData n ω j f - fluidLiveMean M s f) =
    sqrt N * (liveMean M.toSamplerData n ω j f - fluidLiveMean M u f) +
    sqrt N * (fluidLiveMean M u f - fluidLiveMean M s f) by ring,
    grid_unshifted_live_fluctuation]
  apply (abs_add_le ..).trans
  apply le_trans (add_le_add ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)) le_rfl)
  simp only [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  change |centeredRecord M n ω u (cutTest M q f)| + sqrt N*|gridBoundaryMean M n ω j f| +
    sqrt N*|fluidRecordMean M u (cutTest M q f)-fluidLiveMean M u f| +
    sqrt N*|fluidLiveMean M u f-fluidLiveMean M s f| ≤ _
  apply le_trans (add_le_add (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hγ
    (sqrt_nonneg N))) hcenter) hfluid)
  apply le_of_eq
  ring

/-- G5.63–64 for deterministic bounded Borel tests. One constant works
for every test with the specified envelope, including row-dependent tests. -/
theorem live_sup_moment_order_borel (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (p : ℕ) (hp : 0 < p) (C : ℝ) :
    ∃ A : ℝ, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ C) → ∀ n,
      let X := supError H (fun ω t => sqrt (population n) *
        (liveMean M.toSamplerData n ω (completed n t) f - fluidLiveMean M t f))
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ A := by
  let K := max 1 C
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨W,_,hw⟩ := wordOrbitRecord_uniform_order_all (m := 1) M p hp hH
  obtain ⟨Q,_,hq⟩ := scaledCurrentCutoff_moments_order M p hp hH
  let R := ((log (2*H+3)+p)/sqrt 2 + 2/exp 1)/copyExponent (2*H+1)
  refine ⟨K*(W*((1:ℕ)+1:ℝ)^2 + R + exp H * Q + 2), ?_⟩
  intro f hf hC
  have hb (x) : |f x| ≤ K := (hC x).trans (le_max_right ..)
  let G := fun (_ : Fin 1) (x : Point d) => f x / K
  have hG (j) : Measurable (G j) := hf.div_const K
  have bG (j x) : |G j x| ≤ 1 := by
    rw [show G j x = _ from rfl, abs_div,abs_of_pos hK,div_le_one hK]
    exact hb _
  intro n X
  let N := population n
  let μ := runLaw M.toSamplerData n
  let U := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M G 1 n ω t
  let A := fun ω => sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω
  let V := scaledCurrentCutoffGrid M n H
  let Z := K • (U + A + exp H • V + fun _ => (2:ℝ))
  have hu := hw G hG bG 1 n
  have ha : MemLp A p μ := (lpNorm_scaled_historicalAtomMaximum_le_order M n p hp hH).1
  have hA : lpNorm A p μ ≤ R := lpNorm_scaled_historicalAtomMaximum_uniform_order M n p hp hH
  have hv := (hq n).2.2
  have hz : MemLp Z p μ := (((hu.1.add ha).add (hv.1.const_smul _)).add (memLp_const _)).const_smul _
  have hN : 0 < N := by unfold N population; positivity
  have hsqrt : 1 ≤ sqrt N := by
    rw [Real.one_le_sqrt]
    unfold N population
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbound (ω) (s : ClockInterval H) : |sqrt (population n) * (liveMean M.toSamplerData n ω (completed n s) f - fluidLiveMean M s f)| ≤ Z ω := by
    apply (abs_live_fluctuation_le_unshifted_trim M n ω s.2 hf hb).trans
    let j := completed n s
    let u := (j:ℝ)/N
    let q := currentMass M n ω j
    let a : Icc (0:ℝ) 1 := ⟨q,currentMass_bounds M n ω j⟩
    have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le s.2.1))
    have ht : u ∈ Icc 0 H := ⟨by unfold u; positivity, hus.trans s.2.2⟩
    have he : cutTest M q f = K • cutTest M q (G 0) := by
      funext x
      by_cases h : M.mass x < q <;> simp [cutTest,h,G,mul_div_cancel₀ _ hK.ne']
    have hrec : |centeredRecord M n ω u (cutTest M q f)| ≤ K*U ω := by
      rw [he,centeredRecord_smul,abs_mul,abs_of_pos hK]
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact (le_wordOrbitRecord M hG bG ω ht.1 (⟨0,[.cut a],le_rfl⟩ : WordOrbitIndex 1 1)).trans
        (le_ciSup (f := fun t : ClockInterval H => wordOrbitRecord M G 1 n ω t)
          ⟨_,forall_mem_range.mpr fun t => (wordOrbitRecord_bounds M hG bG 1 n ω t.2).2⟩ ⟨u,ht⟩)
    have hsmall : 2/sqrt N ≤ 2 := div_le_self (by norm_num) hsqrt
    apply le_trans (add_le_add hrec (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hsmall) hK.le))
    change K*U ω + K*(A ω + exp H*V ω + 2) ≤ K*(U ω+A ω+exp H*V ω+2)
    exact le_of_eq (by ring)
  have hm : Measurable X := by
    apply measurable_supError_of_right hH
    · intro t _
      exact ((measurable_liveMean _ n (completed n t) hf).sub_const
        (fluidLiveMean M t f)).const_mul _
    · intro ω t _
      have hl : Tendsto (fun s => liveMean M.toSamplerData n ω (completed n s) f)
          (𝓝[≥] t) (𝓝 (liveMean M.toSamplerData n ω (completed n t) f)) :=
        tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun s hs =>
          congrArg (fun k => liveMean M.toSamplerData n ω k f) hs.symm)
      exact (hl.sub (continuous_fluidLiveMean_borel M hf hb
        ).continuousWithinAt.tendsto).const_mul _
    · exact fun ω => ⟨Z ω,fun s hs => hbound ω ⟨s,hs⟩⟩
  have hd (ω) : ‖X ω‖ ≤ Z ω := by
    have hx : 0 ≤ X ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    rw [Real.norm_of_nonneg hx]
    let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
    exact ciSup_le (hbound ω)
  refine ⟨hz.mono' hm.aestronglyMeasurable (ae_of_all _ hd), (lpNorm_mono_real hz hd).trans ?_⟩
  have hp' : (1:ENNReal) ≤ p := by exact_mod_cast hp
  unfold Z
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hK.le]
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply (lpNorm_add_le ((hu.1.add ha).add (hv.1.const_smul _)) hp').trans
  refine add_le_add ((lpNorm_add_le (hu.1.add ha) hp').trans (add_le_add ?_ ?_)) ?_
  · exact (lpNorm_add_le hu.1 hp').trans (add_le_add hu.2 hA)
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left hv.2 (exp_pos _).le
  · simp [hp.ne']

/-- The raw physical live supremum has row-uniform moments of every positive
integer order under the original product measures. -/
theorem live_sup_moment_order (M : Model d) (F : Tests M m l) {H : ℝ} (hH : 0 ≤ H)
    (i : Fin l) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n,
      let X := supError H (fun ω t => fluctuation M F n ω t (.live i))
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C := by
  obtain ⟨C,hC⟩ := F.bounded_base i
  obtain ⟨A,hA⟩ := live_sup_moment_order_borel M hH p hp C
  exact ⟨A,hA (F.continuous_base i).measurable hC⟩

end NestedSampling
