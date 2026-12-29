module

public import ParticleGrowingRecursion
public import ParticleGrowingLocal
public import ParticleGrowingPolygonMoment
public import ResidualTimeIntegral
import all ParticleGrowingBracket
import all RefreshNoiseEquation

/-! # Dominating the batch drift residual

The fixed-mark diagonal is Borel on the open time interval. G4.58 uses a uniform
second moment for each deterministic section, including the interpolated
record evaluated at the section's generator. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem generator_properties (s : ℝ) (hs : 0 < s)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (refreshBackwardGenerator M S.moves s f) ∧
    ∀ x, |refreshBackwardGenerator M S.moves s f x| ≤ 2*C :=
  S.generator_measurable_bound hs hf hb

theorem polygon_moment (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n s, s ∈ Icc 0 H →
      ∀ {f : Point d → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
      MemLp (fun ω => polygon S (K n) ω s f) 2 (runLaw M (K n)) ∧
      lpNorm (fun ω => polygon S (K n) ω s f) 2 (runLaw M (K n)) ≤ L*C := by
  obtain ⟨L,hL,h⟩ := fixedRecordPath_moment_all S hrev K hp 2 (by decide) hH
  refine ⟨L,hL,?_⟩
  intro n s hs f hf C hb
  obtain ⟨hm,hl⟩ := h n hf hb
  norm_num only [Nat.cast_ofNat] at hm hl
  have hle (ω) : |polygon S (K n) ω s f| ≤ ‖fixedRecordPath S (K n) (H := H) f ω‖ :=
    ContinuousMap.norm_coe_le_norm (fixedRecordPath S (K n) (H := H) f ω) (⟨s,hs⟩ : ClockInterval H)
  refine ⟨hm.mono (measurable_polygon S (K n) s hf).aestronglyMeasurable (ae_of_all _ hle),
    (lpNorm_mono_real hm.norm hle).trans ?_⟩
  rwa [lpNorm_norm hm.aestronglyMeasurable]

theorem measurable_predictiveDrift (k : Width n) (j : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω => predictiveDrift S k ω j f) :=
  measurable_const.mul ((measurable_prediction S k (measurable_live S k j)
    ((measurable_pi_apply j).comp measurable_snd).fst hf).sub_const _)

theorem drift_moment (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n j, time (K n) j ≤ H →
      ∀ {f : Point d → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
      MemLp (fun ω => predictiveDrift S (K n) ω j f) 2 (runLaw M (K n)) ∧
      lpNorm (fun ω => predictiveDrift S (K n) ω j f) 2 (runLaw M (K n)) ≤ L*C := by
  obtain ⟨L,hL,h⟩ := fluctuations_bound_all S hrev K hp 2 (by decide) hH
  refine ⟨L,hL,?_⟩
  intro n j hj f hf C hb
  obtain ⟨g,hg,bg,he⟩ := exists_unit_mark hf hb
  obtain ⟨Z,_,hm,hl,hZ⟩ := h n hg bg
  norm_num only [Nat.cast_ofNat] at hm hl
  let D (ω) := predictiveDrift S (K n) ω j g
  have hd : MemLp D 2 (runLaw M (K n)) := hm.mono'
    (measurable_predictiveDrift S (K n) j hg).aestronglyMeasurable
    (ae_of_all _ fun ω => (hZ ω j hj).2.2)
  have eq : (fun ω => predictiveDrift S (K n) ω j f) = C • D := by
    funext ω
    have heq (X : Label n → Point d) (o : OrderCode n) :
        prediction S (K n) X o (fun x => C * g x) = C * prediction S (K n) X o g :=
      integral_const_mul _ _
    rw [he, predictiveDrift, heq, fluid_scale,
      Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_left_comm]
    rfl
  rw [eq]
  refine ⟨hd.const_smul _, ?_⟩
  have hc := (abs_nonneg _).trans (hb 0)
  rw [lpNorm_const_smul, Real.nnnorm_of_nonneg hc, mul_comm L]
  exact mul_le_mul_of_nonneg_left ((lpNorm_mono_real hm (fun ω => (hZ ω j hj).2.2)).trans hl) hc

def driftResidualIntegrand (k : Width n) (f : Point d → ℝ) (s : ℝ) (ω : Noise M k) : ℝ :=
  cellDrift S k f s ω - polygon S k ω s (refreshBackwardGenerator M S.moves s f)

theorem driftResidualIntegrand_regular (k : Width n) (t : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (fun p : Ioo (0:ℝ) t × Noise M k => driftResidualIntegrand S k f p.1 p.2) ∧
    ∃ B : ℝ, ∀ s ∈ Ioo 0 t, ∀ ω, |driftResidualIntegrand S k f s ω| ≤ B := by
  let U := Ioo (0:ℝ) t
  let Ω := Noise M k
  have hA : Measurable (fun p : U × Point d => refreshBackwardGenerator M S.moves p.1 f p.2) :=
    measurable_refreshOrderedResponse_param M S.moves S.markov_moves
      (k := 1) (u := fun (s : U) (_ : Fin 1) => (s:ℝ)) (fun _ => measurable_subtype_coe)
      (fun s _ => s.2.1) (f := fun _ => f) (hf.comp measurable_snd)
  have ht : Measurable (fun p : U × Ω => (p.1:ℝ)) := measurable_subtype_coe.comp measurable_fst
  have hΞ := measurable_polygon_param S k (ω := fun p : U × Ω => p.2) measurable_snd ht
    (f := fun p => refreshBackwardGenerator M S.moves p.1 f) (hA.comp (measurable_fst.fst.prodMk measurable_snd))
  have hj := (ht.div_const (step k)).nat_floor
  have hD := (measurable_from_prod_countable_left
    (f := fun q : Ω × ℕ => predictiveDrift S k q.1 q.2 f)
    (fun l => measurable_predictiveDrift S k l hf)).comp (measurable_snd.prodMk hj)
  refine ⟨(hD.const_mul _).sub hΞ, |fraction k / step k| * (Real.sqrt (population n) * (C+C)) +
    (2 * Real.sqrt (population n) * (1+t)*(2*C) + (width k : ℝ) / Real.sqrt (population n) * (2*(2*C))), ?_⟩
  intro s hs ω
  obtain ⟨hg,bg⟩ := generator_properties S s hs.1 hf hb
  refine (abs_sub ..).trans (add_le_add ?_ (abs_polygon_le S k ω ⟨hs.1.le,hs.2.le⟩ hg bg))
  rw [cellDrift, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_predictiveDrift_le S k ω _ hb) (abs_nonneg _)

end ParticleReview.Growing
