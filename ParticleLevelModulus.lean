module

public import ParticleLevel
public import ParticleOscillation

/-! # A2. The level modulus of the four capped strict reports

G5.19 and G5.30 apply to both strict cuts for a fixed bounded Borel mark.
The two deterministic coefficients are continuous even if the mark is only
measurable. The cap stays beyond the entire level interval in the use of A1.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {B H : ℝ}

/-- G5.19 for depth-one strict cuts. On a single row the same random envelope
works for every choice of record time and cut mass, including the diagonal. -/
theorem movingCut_envelope (hrev : S.Reversible) (hB : 0 ≤ B) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (bf : ∀ x, |f x| ≤ C) (p : ℕ) (hp : 0 < p) :
    ∃ K : ℝ, ∀ n, ∃ Z : Noise M.toSamplerData n → ℝ,
      MemLp Z p (runLaw M.toSamplerData n) ∧ lpNorm Z p (runLaw M.toSamplerData n) ≤ K ∧
      ∀ ω (t : ClockInterval B) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
        |S.centeredRecord n ω t (cutTest M u f)| ≤ Z ω := by
  let L := max 1 C
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  let G := fun (_ : Fin 1) x => f x / L
  have hG (a) : Measurable (G a) := hf.div_const _
  have bG (a x) : |G a x| ≤ 1 := by
    rw [show G a x = f x / L from rfl,abs_div,abs_of_pos hL,div_le_one hL]
    exact (bf x).trans (le_max_right ..)
  obtain ⟨D,_,hD⟩ := S.wordOrbitRecord_uniform_order_all (m := 1) hrev p hp hB
  refine ⟨L * (D * ((1:ℕ)+1:ℝ)^2),fun n => ?_⟩
  let Y := fun ω => ⨆ t : ClockInterval B, S.wordOrbitRecord G 1 n ω t
  obtain ⟨hi,hy⟩ := hD G hG bG 1 n
  refine ⟨L • Y,hi.const_smul L,?_,fun ω t u hu => ?_⟩
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hL.le]
    exact mul_le_mul_of_nonneg_left hy hL.le
  have he : cutTest M u f = fun x => L * cutTest M u (G 0) x := by
    funext x
    by_cases h : M.mass x < u <;> simp [cutTest,h,G,mul_div_cancel₀ _ hL.ne']
  rw [he,S.centeredRecord_mul,abs_mul,abs_of_pos hL]
  apply mul_le_mul_of_nonneg_left _ hL.le
  exact (S.le_wordOrbitRecord hG bG ω t.2.1
    (⟨0,[.cut ⟨u,hu⟩],le_rfl⟩ : WordOrbitIndex 1 1)).trans
    (le_ciSup (f := fun s : ClockInterval B => S.wordOrbitRecord G 1 n ω s)
      ⟨_,forall_mem_range.mpr fun s => (S.wordOrbitRecord_bounds hG bG 1 n ω s.2).2⟩ t)

/-- G5.30 after multiplying the diagonal moving-cut process by a continuous
coefficient on the level interval. -/
theorem weightedCut_oscillation (hrev : S.Reversible) (hB : 0 ≤ B)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (bf : ∀ x, |f x| ≤ C)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 B)) :
    OscillationBound M B (fun n ω t => g t * S.centeredRecord n ω t (cutTest M (r t) f)) := by
  have h : OscillationBound M B (fun n ω t => S.centeredRecord n ω t (cutTest M (r t) f)) := by
    intro ε hε
    filter_upwards [S.movingCut_timeModulus_lpNorm hrev hB hf bf hε] with δ hδ
    filter_upwards [hδ] with n hn
    exact ⟨_,hn.1,hn.2,fun ω _ _ hst => dist_le_timeModulus
      ⟨_,fun s => S.movingCutRecord_bound n hf bf ω s (r s)⟩ hst⟩
  apply h.weight hg
  obtain ⟨K,hK⟩ := movingCut_envelope S hrev hB hf bf 2 (by decide)
  refine ⟨K,fun n => ?_⟩
  obtain ⟨Z,hi,hl,hZ⟩ := hK n
  exact ⟨Z,by simpa using hi,by simpa using hl,fun ω t => hZ ω t (r t)
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1)⟩⟩

/-- A1's signed projection with the coefficients evaluated at each moving level.
The two cuts and the cap error all refer to the very same physical trajectory. -/
theorem level_oscillation (hrev : S.Reversible) (F : Fin a → LevelTest d)
    (hB : 0 ≤ B) (hH : B < H) (i : Fin a) :
    OscillationBound M B (fun n ω t => levelValue S F H n ω t i) := by
  let f := (F i).mark
  let j := (F i).kind
  let u := fun t => if j = 0 then (-1:ℝ) else if j = 1 then r t
    else if j = 2 then -fluidLiveMean M t f else 0
  let z := fun t => if j = 0 then (0:ℝ) else if j = 1 then 0 else if j = 2 then 1 else r t
  have hr : Continuous r := Real.continuous_exp.comp continuous_id.neg
  have hm := continuous_fluidLiveMean_borel M (F i).measurable (F i).bounded.choose_spec
  have hu : Continuous u := by
    unfold u
    split_ifs <;> first | exact continuous_const | exact hr | exact hm.neg
  have hz : Continuous z := by
    unfold z
    split_ifs <;> first | exact continuous_const | exact hr
  have h₁ := weightedCut_oscillation S hrev hB (measurable_const (a := (1:ℝ)))
    (fun _ => abs_one.le) hu.continuousOn
  have h₂ := weightedCut_oscillation S hrev hB (F i).measurable (F i).bounded.choose_spec
    hz.continuousOn
  have he := (hitComparison S hrev B H hB hH f (F i).measurable (F i).bounded j).oscillationBound
  have hval : (fun n ω t => levelValue S F H n ω t i) = fun n ω t =>
      hitError S H f j n ω t + (u t * S.centeredRecord n ω t (cutTest M (r t) (fun _ => 1)) +
        z t * S.centeredRecord n ω t (cutTest M (r t) f)) := by
    funext n ω t
    simp only [levelValue,hitValue,hitCentre,hitError,u,z,j,f]
    split_ifs <;> ring
  rw [hval]
  exact he.add (h₁.add h₂)

/-- G5.25 and G5.30 for the actual capped reports over [0,B], including
the values returned on misses and first successes at the terminal event. -/
theorem level_modulus_lpNorm (hrev : S.Reversible) (F : Fin a → LevelTest d)
    (hB : 0 ≤ B) (hH : B < H) (i : Fin a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      let X := fun ω => timeModulus (fun t : ClockInterval B => levelValue S F H n ω t i) δ
      MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤ ε :=
  (level_oscillation S hrev F hB hH i).timeModulus_lpNorm hB
    (fun n t _ => measurable_levelValue S F H n t i)
    (fun n ω t ht => continuousWithinAt_levelValue S F H n ω i t ht.1)
    (fun n ω => ⟨_,(level_raw_bound S F H n B i).choose_spec ω⟩) hε

end ParticleReview
