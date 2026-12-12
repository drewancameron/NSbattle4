module

public import HigherWordSourceMoments

/-! # Interpolated and completed innovation maxima on physical word orbits (G3.25) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

/-- The CLT-scaled cumulative birth innovations, either completed or interpolated in event time. -/
def scaledBirthInnovation (D : SamplerData d) (n : ℕ) (raw : Bool)
    (f : Point d → ℝ) (ω : Noise D n) (t : ℝ) : ℝ :=
  if raw then birthNoiseSum D n f (completed n t) ω / sqrt (population n)
  else sqrt (population n) * birthNoiseAt D n f t ω

/-- Supremum over all members of the indicated parameterized physical class and all clock times. -/
def birthInnovationMaximum {ι : Type*} (D : SamplerData d) (n : ℕ) (H : ℝ) (raw : Bool)
    (G : ι → Point d → ℝ) (ω : Noise D n) : ℝ :=
  ⨆ i, supError H (scaledBirthInnovation D n raw (G i)) ω

private def innovationTime (n : ℕ) (raw : Bool) (t : ℝ) : ℝ :=
  if raw then completed n t / population n else t

private theorem innovationTime_mem (n : ℕ) (raw : Bool) {H t : ℝ} (ht : t ∈ Icc 0 H) :
    innovationTime n raw t ∈ Icc 0 H := by
  cases raw
  · exact ht
  · have hN : 0 < population n := by unfold population; positivity
    exact ⟨div_nonneg (Nat.cast_nonneg _) hN.le, le_trans ((div_le_iff₀ hN).mpr
      (by rw [mul_comm]; exact Nat.floor_le (mul_nonneg hN.le ht.1))) ht.2⟩

private theorem scaledBirthInnovation_eq_sub (D : SamplerData d) (n : ℕ) (raw : Bool)
    (f : Point d → ℝ) (ω : Noise D n) (t : ℝ) :
    scaledBirthInnovation D n raw f ω t = interpolatedSource D n f ω (innovationTime n raw t) -
      interpolatedSource D n f ω 0 := by
  have h0 : birthNoiseAt D n f 0 ω = 0 := by simp [birthNoiseAt,completed,birthNoiseSum]
  cases raw
  · simp [scaledBirthInnovation,innovationTime,interpolatedSource,h0]
  · have hN : 0 < population n := by unfold population; positivity
    let k := completed n t
    have hg : population n * (k/population n) = k := by field_simp
    have hS := scaled_birthNoiseAt_sub_completed D n ω (k/population n) f
    simp only [completed_grid,hg,sub_self,zero_mul,zero_div] at hS
    simp only [scaledBirthInnovation,innovationTime,ite_true,interpolatedSource,h0,mul_zero,add_zero,
      add_sub_cancel_left]
    exact (sub_eq_zero.mp hS).symm

/-- The normalized jump between the two conventions on the whole time/word class. -/
theorem birthInnovationMaximum_gap_le {ι : Type*} [Nonempty ι] (D : SamplerData d) (n : ℕ)
    {H : ℝ} (hH : 0 ≤ H) (G : ι → Point d → ℝ) (hb : ∀ i x, |G i x| ≤ 1) (ω : Noise D n) :
    (⨆ i, supError H (fun ω t => scaledBirthInnovation D n false (G i) ω t -
      scaledBirthInnovation D n true (G i) ω t) ω) ≤ 2/sqrt (population n) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  exact ciSup_le fun i => ciSup_le fun t => by
    simpa only [scaledBirthInnovation,Bool.false_eq_true,ite_false,ite_true,mul_one] using
      abs_scaled_birthNoiseAt_sub_completed_le D n ω t.2.1 (hb i)

private theorem measurable_scaledBirthInnovation_sup (D : SamplerData d) (n : ℕ) (raw : Bool)
    {H : ℝ} (hH : 0 ≤ H) {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    Measurable (supError H (scaledBirthInnovation D n raw f)) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨i,j,a,ha,he⟩ := interpolatedSource_knots D n f H
  let τ (t : ClockInterval H) : ClockInterval H := ⟨innovationTime n raw t,innovationTime_mem n raw t.2⟩
  let z₀ (ω) := interpolatedSource D n f ω 0
  have he₀ (ω) : z₀ ω = sqrt (population n) * (liveMean D n ω 0 f - ∫ x, f x ∂D.prior) := by
    simp [z₀,interpolatedSource,birthNoiseAt,completed,birthNoiseSum]
  have hm₀ : Measurable z₀ := by
    simp_rw [show z₀ = _ from funext he₀]
    exact ((measurable_liveMean D n 0 hf).sub_const _).const_mul _
  have hS := martingale_birthNoiseSum D n f hf ⟨1,hb⟩
  have hm (k : ℕ) : Measurable (sourceNumerator D n f k) :=
    (Finset.measurable_fun_sum Finset.univ fun i _ =>
      ((hf.comp ((measurable_pi_apply i).comp measurable_fst)).sub_const _)).add
      ((hS.stronglyAdapted k).measurable.mono ((completedFiltration D n).le _) le_rfl)
  let X (ω : Noise D n) (k : Fin (⌈population n*H⌉₊+1)) := sourceNumerator D n f k ω / sqrt (population n) - z₀ ω
  have hX : Measurable X := Measurable.of_eval fun k => ((hm k).div_const _).sub hm₀
  have hval (ω) (t : ClockInterval H) : scaledBirthInnovation D n raw f ω t =
      (1-a (τ t))*X ω (i (τ t)) + a (τ t)*X ω (j (τ t)) := by
    rw [scaledBirthInnovation_eq_sub,show innovationTime n raw t = (τ t).val from rfl,he]
    dsimp only [X,z₀]
    ring
  change Measurable fun ω => ⨆ t : ClockInterval H, |scaledBirthInnovation D n raw f ω t|
  simp_rw [hval]
  exact (measurable_grid_sup (i ∘ τ) (j ∘ τ) (a ∘ τ) fun t => ha (τ t)).comp hX

private theorem sourceClass_bound {ι : Type*} (D : SamplerData d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (G : ι → Point d → ℝ) (hb : ∀ i x, |G i x| ≤ 1) (ω : Noise D n) (i : ι) :
    supError H (interpolatedSource D n (G i)) ω ≤ 2*sqrt (population n)*(1+H) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  exact ciSup_le fun t => (abs_interpolatedSource_unit_le D n ω t.2.1 (hb i)).trans (by gcongr; exact t.2.2)

private theorem abs_scaledBirthInnovation_le_source (D : SamplerData d) (n : ℕ) (raw : Bool)
    {H : ℝ} (hH : 0 ≤ H) (f : Point d → ℝ) (ω : Noise D n) (t : ClockInterval H) :
    |scaledBirthInnovation D n raw f ω t| ≤ 2*supError H (interpolatedSource D n f) ω := by
  rw [scaledBirthInnovation_eq_sub]
  apply (abs_sub _ _).trans
  have h₁ := abs_interpolatedSource_le_supError D n f ω (⟨innovationTime n raw t,innovationTime_mem n raw t.2⟩ : ClockInterval H)
  have h₂ := abs_interpolatedSource_le_supError D n f ω (⟨0, le_rfl,hH⟩ : ClockInterval H)
  linarith

/-- Both completed and interpolated evaluation times belong to the clock interval.
Each innovation is the source at that time minus its initial value. -/
theorem birthInnovationMaximum_le_twice_source {ι : Type*} [Nonempty ι]
    (D : SamplerData d) (n : ℕ) (raw : Bool) {H : ℝ} (hH : 0 ≤ H)
    (G : ι → Point d → ℝ) (hb : ∀ i x, |G i x| ≤ 1) (ω : Noise D n) :
    birthInnovationMaximum D n H raw G ω ≤ 2*(⨆ i, supError H (interpolatedSource D n (G i)) ω) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  apply ciSup_le
  intro i
  apply ciSup_le
  intro t
  exact (abs_scaledBirthInnovation_le_source D n raw hH _ ω t).trans (mul_le_mul_of_nonneg_left
    (le_ciSup (f := fun i => supError H (interpolatedSource D n (G i)) ω)
      ⟨_,forall_mem_range.mpr (sourceClass_bound D n hH G hb ω)⟩ i) (by norm_num))

private theorem innovation_maximum_transfer {ι β : Type*} [Nonempty ι] [Nonempty β] [Countable β]
    (D : SamplerData d) (n : ℕ) (raw : Bool) {H : ℝ} (hH : 0 ≤ H) (G : ι → Point d → ℝ)
    (hG : ∀ i, Measurable (G i)) (hb : ∀ i x, |G i x| ≤ 1)
    (r : β → ι) (q : ι → ℕ → β)
    (hc : ∀ i ω t, Tendsto (fun j => interpolatedSource D n (G (r (q i j))) ω t) atTop
      (𝓝 (interpolatedSource D n (G i) ω t)))
    {p : ENNReal} (hZ : MemLp (fun ω => ⨆ i, supError H (interpolatedSource D n (G i)) ω) p (runLaw D n))
    {B : ℝ} (hB : lpNorm (fun ω => ⨆ i, supError H (interpolatedSource D n (G i)) ω) p (runLaw D n) ≤ B) :
    MemLp (birthInnovationMaximum D n H raw G) p (runLaw D n) ∧
      lpNorm (birthInnovationMaximum D n H raw G) p (runLaw D n) ≤ 2*B := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let Z := fun ω => ⨆ i, supError H (interpolatedSource D n (G i)) ω
  let V i := scaledBirthInnovation D n raw (G i)
  let Y := birthInnovationMaximum D n H raw G
  have hv ω i (t : ClockInterval H) : |V i ω t| ≤ 2 * (2*sqrt (population n)*(1+H)) :=
    (abs_scaledBirthInnovation_le_source D n raw hH (G i) ω t).trans
      (mul_le_mul_of_nonneg_left (sourceClass_bound D n hH G hb ω i) (by norm_num))
  have hs ω i : supError H (V i) ω ≤ 2 * (2*sqrt (population n)*(1+H)) := ciSup_le (hv ω i)
  have hle ω i (t : ClockInterval H) : |V i ω t| ≤ supError H (V i) ω :=
    le_ciSup (f := fun t : ClockInterval H => |V i ω t|) ⟨_,forall_mem_range.mpr (hv ω i)⟩ t
  have hred (ω) : Y ω = ⨆ j : β, supError H (V (r j)) ω := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      apply ciSup_le
      intro t
      have hconv : Tendsto (fun j => V (r (q i j)) ω t) atTop (𝓝 (V i ω t)) := by
        simpa only [V,scaledBirthInnovation_eq_sub] using (hc i ω (innovationTime n raw t)).sub (hc i ω 0)
      apply le_of_tendsto hconv.abs
      exact Eventually.of_forall fun j => (hle ω _ t).trans
        (le_ciSup (f := fun j : β => supError H (V (r j)) ω) ⟨_,forall_mem_range.mpr fun j => hs ω (r j)⟩ (q i j))
    · exact ciSup_le fun j => le_ciSup (f := fun i => supError H (V i) ω) ⟨_,forall_mem_range.mpr (hs ω)⟩ (r j)
  have hm : Measurable Y := by
    rw [funext hred]
    exact Measurable.iSup fun j => measurable_scaledBirthInnovation_sup D n raw hH (hG (r j)) (hb (r j))
  have hn (ω) : 0 ≤ Y ω := Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _
  have habs (ω) : ‖Y ω‖ ≤ ((2:ℝ) • Z) ω := (Real.norm_of_nonneg (hn ω)).trans_le
    (birthInnovationMaximum_le_twice_source D n raw hH G hb ω)
  exact ⟨(hZ.const_smul (2:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ habs),
    (lpNorm_mono_real (hZ.const_smul (2:ℝ)) habs).trans
      (by simpa [lpNorm_const_smul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 2))⟩

/-- G3.29's mixed finite-word consequence for the actual birth innovations. Both
the interpolated path and the completed path satisfy the factor-two norm bound. -/
theorem wordOrbitInnovation_uniform {m : ℕ} [NeZero m] (M : Model d) {F : Fin m → Point d → ℝ}
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) (raw : Bool) :
    let Y := birthInnovationMaximum M.toSamplerData n H raw (wordOrbitTest M F (k := k))
    MemLp Y 2 (runLaw M.toSamplerData n) ∧ lpNorm Y 2 (runLaw M.toSamplerData n) ≤
      2*(fullWordEntropyConstant M m * wordSourceChainConstant M H * ((k:ℝ)+1)^2) := by
  obtain ⟨hm,h⟩ := wordOrbitSource_uniform M hf hb k n hH
  exact innovation_maximum_transfer _ n raw hH _ (fun i => (wordOrbitTest_properties M hf hb i).1)
    (fun i => (wordOrbitTest_properties M hf hb i).2) RationalWordOrbitIndex.toReal WordOrbitIndex.approx
    (tendsto_interpolatedSource_wordOrbitApprox M hf hb) hm h

/-- G4.18 also controls both completed and interpolated birth innovations. On each run the source at its initial time is subtracted at every subsequent time. -/
theorem wordOrbitInnovation_uniform_order {m : ℕ} [NeZero m] (M : Model d) (p : ℕ)
    (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (k n : ℕ) (raw : Bool),
        let Y := birthInnovationMaximum M.toSamplerData n H raw (wordOrbitTest M F (k := k))
        MemLp Y p (runLaw M.toSamplerData n) ∧
          lpNorm Y p (runLaw M.toSamplerData n) ≤ C*((k:ℝ)+1)^2 := by
  obtain ⟨B,hB,hsrc⟩ := wordOrbitSource_uniform_order (m := m) M p hp hH
  refine ⟨2*B, by positivity, ?_⟩
  intro F hf hb k n raw
  obtain ⟨hm,hs⟩ := hsrc F hf hb k n
  rw [mul_assoc]
  exact innovation_maximum_transfer _ n raw hH _ (fun i => (wordOrbitTest_properties M hf hb i).1)
    (fun i => (wordOrbitTest_properties M hf hb i).2) RationalWordOrbitIndex.toReal WordOrbitIndex.approx
    (tendsto_interpolatedSource_wordOrbitApprox M hf hb) hm hs

private def castInflowIndex {m k : ℕ} (q : InflowOrbitIndex m k (Icc (0:ℚ) 1)) :
    InflowOrbitIndex m k (Icc (0:ℝ) 1) := ⟨q.1,q.2.val.map castWordMass,by simpa using q.2.property⟩

private theorem inflowOrbitToWord_cast {m k : ℕ} (q : InflowOrbitIndex m k (Icc (0:ℚ) 1)) :
    inflowOrbitToWord id (castInflowIndex q) = inflowOrbitToWord castWordMass q := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [inflowOrbitToWord,castInflowIndex,List.map_map,Function.comp_def]

/-- G3.25 with its two physical leaves and inflow-only entropy constant. -/
theorem inflowWordOrbitInnovation_uniform (M : Model d) {F : Fin 2 → Point d → ℝ}
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) (raw : Bool) :
    let G := fun z : InflowOrbitIndex 2 k (Icc (0:ℝ) 1) => wordOrbitTest M F (inflowOrbitToWord id z)
    let Y := birthInnovationMaximum M.toSamplerData n H raw G
    MemLp Y 2 (runLaw M.toSamplerData n) ∧ lpNorm Y 2 (runLaw M.toSamplerData n) ≤
      2*(inflowEntropyConstant M * wordSourceChainConstant M H * ((k:ℝ)+1)^2) := by
  intro G Y
  obtain ⟨hm,h⟩ := inflowWordOrbitSource_uniform M hf hb k n hH
  apply innovation_maximum_transfer _ n raw hH G (fun i => (wordOrbitTest_properties M hf hb _).1)
    (fun i => (wordOrbitTest_properties M hf hb _).2) castInflowIndex rationalInflowApprox _ hm h
  intro i ω t
  simpa only [G,inflowOrbitToWord_cast,rationalInflowApprox_word] using
    tendsto_interpolatedSource_wordOrbitApprox M hf hb (inflowOrbitToWord id i) ω t

end NestedSampling
