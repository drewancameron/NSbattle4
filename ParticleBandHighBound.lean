module

public import ParticleLateRank

/-! # Twelfth-moment bounds for adaptive observations of completed totals

As in `L2Cap`, the upper comparison holds on every stream. A twelfth
moment leaves a sixth-order tail after localization and a cubic tail
after inverting the rank comparison. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.High
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Ω → ℝ} {c a b : ℝ}

/-- An a.e. strongly measurable upper bound with L¹² norm at most a. -/
def Cap (μ : Measure Ω) (X : Ω → ℝ) (a : ℝ) : Prop :=
  ∃ U : Ω → ℝ, MemLp U 12 μ ∧ lpNorm U 12 μ ≤ a ∧ ∀ ω, X ω ≤ U ω

theorem Cap.of_norm (hm : MemLp X 12 μ) (hl : lpNorm X 12 μ ≤ a) :
    Cap μ (fun ω => |X ω|) a :=
  ⟨fun ω => ‖X ω‖,hm.norm,(lpNorm_norm hm.aestronglyMeasurable _).le.trans hl,
    fun _ => le_rfl⟩

theorem Cap.lp (h : Cap μ X a) (hle : ∀ ω, |Y ω| ≤ X ω) :
    lpNorm Y 12 μ ≤ a := by
  obtain ⟨_,hu,hl,h⟩ := h
  exact (lpNorm_mono_real hu (fun ω => (hle ω).trans (h ω))).trans hl

theorem Cap.upper (h : Cap μ X a) (hle : ∀ ω, Y ω ≤ X ω) : Cap μ Y a := by
  obtain ⟨U,hu,hl,h⟩ := h
  exact ⟨U,hu,hl,fun ω => (hle ω).trans (h ω)⟩

theorem Cap.weaken (h : Cap μ X a) (hle : a ≤ b) : Cap μ X b := by
  obtain ⟨U,hu,hl,h⟩ := h
  exact ⟨U,hu,hl.trans hle,h⟩

theorem Cap.const (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : 0 ≤ a) :
    Cap μ (fun _ => a) a := by
  refine ⟨_,memLp_const a,?_,fun _ => le_rfl⟩
  simp [lpNorm_const (by norm_num : (12:ENNReal) ≠ 0) (NeZero.ne _),abs_of_nonneg ha]

theorem Cap.add (h : Cap μ X a) (g : Cap μ Y b) :
    Cap μ (fun ω => X ω + Y ω) (a+b) := by
  obtain ⟨U,hu,hu',he⟩ := h
  obtain ⟨V,hv,hv',hf⟩ := g
  exact ⟨U+V,hu.add hv,(lpNorm_add_le hu (by norm_num)).trans (add_le_add hu' hv'),
    fun ω => add_le_add (he ω) (hf ω)⟩

theorem Cap.mul (h : Cap μ X a) (hc : 0 ≤ c) :
    Cap μ (fun ω => c * X ω) (c*a) := by
  obtain ⟨U,hu,hl,he⟩ := h
  refine ⟨c • U,hu.const_smul _,?_,fun ω => mul_le_mul_of_nonneg_left (he ω) hc⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hl hc

theorem Cap.sum [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} {A : ι → ℝ}
    (h : ∀ i ∈ s, Cap μ (F i) (A i)) :
    Cap μ (fun ω => ∑ i ∈ s, F i ω) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cap.const μ (le_refl (0:ℝ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {n : ℕ}
  {f : Point d → ℝ}

/-- One bound for every deterministic mark and every completed event,
with the supremum over the marks outside the moment. -/
def TotalControl (S : RefreshSchedule M) (n : ℕ) (A : ℝ) : Prop :=
  ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) → ∀ k : ℕ,
    Cap (runLaw M.toSamplerData n)
      (fun ω => |gridTotal S f n ω k - ∫ x, f x ∂M.prior|) A

theorem TotalControl.rank (h : TotalControl S n a) (ha : b ∈ Icc (0:ℝ) 1) (k : ℕ) :
    Cap (runLaw M.toSamplerData n)
      (fun ω => |gridTotal S (rankMark M b) n ω k - b|) a := by
  have e := h (rankMark_measurable M b) (rankMark_bound M b) k
  rwa [integral_rankMark M ha] at e

theorem TotalControl.trivial (S : RefreshSchedule M) (n : ℕ) : TotalControl S n 2 := by
  intro f hf bf k
  have h : |∫ x, f x ∂M.prior| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := M.prior) (f := f)
      (ae_of_all _ bf)
  apply (Cap.const _ (show (0:ℝ) ≤ 2 by norm_num)).upper
  exact fun ω => (abs_sub ..).trans ((add_le_add (abs_gridTotal S bf n ω k) h).trans (by norm_num))

end ParticleReview.Shrinking.High
