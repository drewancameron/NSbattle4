module

public import AdaptiveWordModulus
public import PolygonTimeModulus

/-! # G5.26–28, strict moving cuts reduced to a finite grid of fixed cuts -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NestedSampling
variable {d : ℕ} {H : ℝ}

/-- The raw moving coordinate, including the strict test at each crossing. -/
def movingCutRecord (M : Model d) (n : ℕ) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) : ℝ :=
  centeredRecord M n ω t (cutTest M (r t) f)

theorem movingCut_test_bound (M : Model d) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (a : ℝ) :
    Measurable (cutTest M a f) ∧ ∀ x, |cutTest M a f x| ≤ B := by
  refine ⟨Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const,
    fun x => ?_⟩
  by_cases h : M.mass x < a
  · simpa [cutTest,h] using hb x
  · simpa [cutTest,h] using (abs_nonneg _).trans (hb x)

theorem movingCutRecord_bound (M : Model d) (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) (a : ℝ) :
    |centeredRecord M n ω t (cutTest M a f)| ≤ 2 * Real.sqrt (population n) * (1+H) * B := by
  obtain ⟨hg,bg⟩ := movingCut_test_bound M hf hb a
  apply (abs_centeredRecord_le M n ω t.2.1 hg bg).trans
  have hB := (abs_nonneg _).trans (hb 0)
  gcongr
  exact t.2.2

/-- A single depth-one word pair gives the centered difference, including either endpoint. -/
theorem dist_cutRecord_le_wordRecordModulus (M : Model d) (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) {a b η : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb' : b ∈ Icc (0:ℝ) 1)
    (hd : dist a b < η) :
    dist (centeredRecord M n ω t (cutTest M a f)) (centeredRecord M n ω t (cutTest M b f)) ≤
      wordRecordModulus M (fun _ : Fin 1 => f) 1 n H η ω := by
  obtain ⟨h₁,b₁⟩ := movingCut_test_bound M hf hb a
  obtain ⟨h₂,b₂⟩ := movingCut_test_bound M hf hb b
  rw [Real.dist_eq,← centeredRecord_sub_bounded M n ω t.2.1 h₁ h₂ b₁ b₂]
  let z : WordDifferenceIndex 1 1 0 η :=
    ⟨0,[],[(false,⟨a,ha⟩,⟨b,hb'⟩)],by simp,by simp,by simpa [Real.dist_eq] using hd⟩
  exact le_wordRecordModulus M (F := fun _ : Fin 1 => f) (fun _ => hf) (fun _ => hb)
    (ω := ω) t.2 z

/-- G5.26 at a deterministic parameter radius, in the order needed for G5.30. -/
theorem movingCut_parameter_lpNorm (M : Model d) (hH : 0 ≤ H) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let X := wordRecordModulus M (fun _ : Fin 1 => f) 1 n H η
      MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤ ε := by
  obtain ⟨C,_,hC⟩ := wordDifferenceRecord_modulus (m := 1) M hH
  let A := C*((1:ℕ)+1:ℝ)^2
  have hη : Tendsto (fun η => wordDifferenceRadius M 1 η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [wordDifferenceRadius] using (tendsto_const_nhds (x := (1:ℝ))).min
      ((h.const_mul (2^(M.T+1)-1)).sqrt)
  have hψ : Tendsto (fun η => A*sourcePsi (wordDifferenceRadius M 1 η)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,sourcePsi,zero_mul,mul_zero] using
      (continuousAt_sourcePsi_zero.tendsto.comp hη).const_mul A
  filter_upwards [hψ.eventually_lt_const hε,self_mem_nhdsWithin] with η hlt hpos
  have hlim : Tendsto (fun n => A*(sourcePsi (wordDifferenceRadius M 1 η) + sourceRho n))
      atTop (𝓝 (A*sourcePsi (wordDifferenceRadius M 1 η))) := by
    simpa only [add_zero] using (tendsto_sourceRho.const_add
      (sourcePsi (wordDifferenceRadius M 1 η))).const_mul A
  filter_upwards [hlim.eventually_lt_const hlt] with n hn
  have hx := hC (fun _ : Fin 1 => f) (fun _ => hf) (fun _ => hb) 1 n η (le_of_lt hpos)
  exact ⟨hx.1,hx.2.trans hn.le⟩

/-- G5.27–28 with one common grid point for the two nearby masses. For δ
small at a fixed η, each endpoint is within η of this point. -/
theorem movingCut_timeModulus_grid (M : Model d) (H : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ A : Set ℝ, A.Finite ∧ A.Nonempty ∧ A ⊆ Icc 0 1 ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ n (ω : Noise M.toSamplerData n),
      timeModulus (movingCutRecord (H := H) M n f ω) δ ≤
        2*wordRecordModulus M (fun _ : Fin 1 => f) 1 n H η ω +
          ⨆ a : A, timeModulus (fun t : ClockInterval H =>
            centeredRecord M n ω t (cutTest M a f)) δ := by
  obtain ⟨A,hA,hfin,hcov⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).finite_cover_balls (half_pos hη)
  have hgrid (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ∃ a : A, dist x a.val < η/2 := by
    obtain ⟨a,ha,hx'⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨⟨a,ha⟩,hx'⟩
  obtain ⟨a₀,_⟩ := hgrid 0 ⟨le_rfl,zero_le_one⟩
  have hc : Continuous (fun t : ClockInterval H => r t) :=
    Real.continuous_exp.comp continuous_subtype_val.neg
  obtain ⟨u,hu,huniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) _ (half_pos hη)
  refine ⟨A,hfin,⟨a₀,a₀.2⟩,hA,?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hu)] with δ hδ
  intro n ω
  let X := wordRecordModulus M (fun _ : Fin 1 => f) 1 n H η ω
  let g (a : A) (t : ClockInterval H) := centeredRecord M n ω t (cutTest M a f)
  let : Fintype A := hfin.fintype
  have hg (a : A) : ∃ B : ℝ, ∀ t, |g a t| ≤ B :=
    ⟨_,fun t => movingCutRecord_bound M n hf hb ω t a⟩
  have hr (t : ClockInterval H) : r t ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1)⟩
  have hx : 0 ≤ X := Real.iSup_nonneg fun t : ClockInterval H =>
    (wordDifferenceRecord_bounds M (F := fun _ : Fin 1 => f) (fun _ => hf) (fun _ => hb)
      1 0 η n ω t.2).1
  have hy : 0 ≤ ⨆ a : A, timeModulus (g a) δ :=
    Real.iSup_nonneg fun a => timeModulus_nonneg (hg a) δ
  apply timeModulus_le (add_nonneg (mul_nonneg (by norm_num) hx) hy)
  intro s t hst
  obtain ⟨a,ha⟩ := hgrid (r s) (hr s)
  have hd : dist (r t) (r s) < η/2 := huniform (a := t) (b := s)
    ((dist_comm t s).trans_lt (hst.trans hδ))
  have ht : dist (r t) a.val < η :=
    (dist_triangle _ (r s) _).trans_lt (by linarith)
  have hs : dist (r s) a.val < η := by linarith
  have h₁ : dist (movingCutRecord M n f ω s) (g a s) ≤ X :=
    dist_cutRecord_le_wordRecordModulus M n hf hb ω s (hr s) (hA a.2) hs
  have h₂ : dist (movingCutRecord M n f ω t) (g a t) ≤ X :=
    dist_cutRecord_le_wordRecordModulus M n hf hb ω t (hr t) (hA a.2) ht
  have h₃ : dist (g a s) (g a t) ≤ ⨆ b : A, timeModulus (g b) δ :=
    (dist_le_timeModulus (hg a) hst).trans (le_ciSup (Set.finite_range (fun b : A => timeModulus (g b) δ)).bddAbove a)
  apply (dist_triangle4_right _ _ (g a s) (g a t)).trans
  change _ ≤ 2*X + ⨆ b : A, timeModulus (g b) δ
  linarith

end NestedSampling
