module

public import EvidenceFittedQuantiles
public import EvidenceFittedVariance

/-! # C1 (53), (55). First accepted point from an independent prior stream -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace NestedSampling
variable {d m : ℕ} {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]

namespace EvidenceRejection

/-- Return the first accepted draw. Use the first input on a stream with no hit. -/
def first (S : Set A) (w : ℕ → A) : A :=
  if h : ∃ i, w i ∈ S then w (Nat.find h) else w 0

theorem measurable_first {S : Ω → Set A} {w : Ω → ℕ → A} (hw : Measurable w)
    (hS : ∀ i, MeasurableSet {y | w y i ∈ S y}) :
    Measurable (fun y => first (S y) (w y)) := by
  let E := {y | ∃ i, w y i ∈ S y}
  have he : MeasurableSet E := by
    simp only [E, Set.ofPred_exists]
    exact MeasurableSet.iUnion hS
  have hfind : Measurable (fun y : E => w y (Nat.find y.2)) := by
    exact Measurable.find (f := fun i (y : E) => w y i)
      (p := fun i (y : E) => w y i ∈ S y) (fun _ => (hw.comp measurable_subtype_coe).eval)
      (fun i => measurable_subtype_coe (hS i)) (fun y => y.2)
  exact Measurable.dite hfind ((hw.comp measurable_subtype_coe).eval (a := 0)) he

private def hit (S T : Set A) (n : ℕ) : Set (ℕ → A) :=
  {w | w n ∈ S ∩ T ∧ ∀ i < n, w i ∉ S}

omit [MeasurableSpace A] in
private theorem hit_pi (S T : Set A) (n : ℕ) :
    hit S T n = Set.pi (↑(Finset.range (n+1)) : Set ℕ)
      (fun i => if i = n then S ∩ T else Sᶜ) := by
  ext w
  simp only [hit, mem_ofPred_eq, mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨h,g⟩ i hi
    split
    · subst i; exact h
    · exact g i (by omega)
  · intro h
    exact ⟨by simpa using h n (by omega), fun i hi => by
      simpa [hi.ne] using h i (by omega)⟩

private theorem measurableSet_hit {S T : Set A} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (n : ℕ) : MeasurableSet (hit S T n) := by
  rw [hit_pi]
  apply MeasurableSet.pi (Finset.countable_toSet _)
  intro i _
  split
  · exact hS.inter hT
  · exact hS.compl

private theorem measure_hit (μ : Measure A) [IsProbabilityMeasure μ] {S T : Set A}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ) (hit S T n) = (μ Sᶜ)^n * μ (S ∩ T) := by
  rw [hit_pi, Measure.infinitePi_pi, Finset.prod_range_succ]
  · rw [Finset.prod_congr (s₂ := Finset.range n) (g := fun _ => μ Sᶜ) rfl
      (fun i hi => by rw [ite_eq_right (Finset.mem_range.mp hi).ne])]
    simp
  · intro i _
    split
    · exact hS.inter hT
    · exact hS.compl

private theorem measure_hits (μ : Measure A) [IsProbabilityMeasure μ] {S T : Set A}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (Measure.infinitePi fun _ : ℕ => μ) (⋃ n, hit S T n) = (μ S)⁻¹ * μ (S ∩ T) := by
  have hd : Pairwise (Function.onFun Disjoint (hit S T)) := by
    intro n m hne
    apply Set.disjoint_left.mpr
    rintro w ⟨hn,hn'⟩ ⟨hm,hm'⟩
    exact hne.lt_or_gt.elim (fun h => hm' _ h hn.1) (fun h => hn' _ h hm.1)
  rw [measure_iUnion hd (measurableSet_hit hS hT)]
  simp only [measure_hit μ hS hT, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [← prob_compl_eq_one_sub hS.compl, compl_compl]

omit [MeasurableSpace A] in
private theorem mem_hits {w : ℕ → A} {S T : Set A} (h : ∃ i, w i ∈ S) :
    w ∈ (⋃ n, hit S T n) ↔ first S w ∈ T := by
  rw [first, dite_eq_left h, mem_iUnion]
  constructor
  · rintro ⟨n, ⟨hs,ht⟩, hn⟩
    rw [(Nat.find_eq_iff h).mpr ⟨hs,hn⟩]
    exact ht
  · exact fun ht => ⟨Nat.find h, ⟨Nat.find_spec h,ht⟩, fun _ => Nat.find_min h⟩

theorem ae_hit (μ : Measure A) [IsProbabilityMeasure μ] {S : Set A}
    (hS : MeasurableSet S) (hp : μ S ≠ 0) :
    ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ), ∃ i, w i ∈ S := by
  have he : {w : ℕ → A | ∃ i, w i ∈ S} = ⋃ n, hit S univ n := by
    ext w
    exact ⟨fun h => (mem_hits h).mpr trivial, fun h => by
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact ⟨n,hn.1.1⟩⟩
  rw [ae_iff]
  change (Measure.infinitePi fun _ : ℕ => μ) {w | ∃ i, w i ∈ S}ᶜ = 0
  rw [he, prob_compl_eq_zero_iff (MeasurableSet.iUnion (measurableSet_hit hS .univ)),
    measure_hits μ hS .univ, inter_univ, ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]

/-- Rejection sampling from a fixed measurable set of positive probability. -/
theorem first_preserving (μ : Measure A) [IsProbabilityMeasure μ] {S : Set A}
    (hS : MeasurableSet S) (hp : μ S ≠ 0) :
    MeasurePreserving (first S) (Measure.infinitePi fun _ : ℕ => μ) (ProbabilityTheory.cond μ S) := by
  have hf : Measurable (first S) :=
    measurable_first (S := fun _ => S) measurable_id (fun i => measurable_pi_apply i hS)
  refine ⟨hf, Measure.ext fun T hT => ?_⟩
  rw [Measure.map_apply hf hT, ProbabilityTheory.cond_apply hS, ← measure_hits μ hS hT]
  apply measure_congr
  filter_upwards [ae_hit μ hS hp] with w hw
  exact propext (mem_hits hw).symm

end EvidenceRejection

/-- The normalized strict physical cut in C1 (55). -/
def massCutLaw (M : Model d) (a : ℝ) : Measure (Point d) :=
  ProbabilityTheory.cond M.prior {x | M.mass x < a}

theorem massCutLaw_probability (M : Model d) {a : ℝ} (ha : a ∈ Ioc 0 1) :
    IsProbabilityMeasure (massCutLaw M a) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure
  intro h
  have hp := prior_mass_cut M ⟨ha.1.le,ha.2⟩
  rw [measureReal_def,h, ENNReal.toReal_zero] at hp
  exact ha.1.ne hp

theorem integral_massCutLaw (M : Model d) {a : ℝ} (ha : a ∈ Icc 0 1) (f : Point d → ℝ) :
    (∫ x, f x ∂massCutLaw M a) = massCutMean M a f := by
  change (∫ x, f x ∂massCutLaw M a) =
    (∫ x, {x | M.mass x < a}.indicator f x ∂M.prior) / a
  have h := prior_mass_cut M ha
  rw [measureReal_def] at h
  rw [massCutLaw, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, h,
    integral_indicator (measurableSet_lt M.measurable_mass measurable_const),
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- C1 (53) uses the empirical threshold directly. -/
def fittedPriorDraw (M : Model d) (X : Fin m → Point d) (a : ℝ) (w : ℕ → Point d) : Point d :=
  EvidenceRejection.first {x | fittedCut M X a x} w

theorem measurable_fittedPriorDraw (M : Model d) {X : Ω → Fin m → Point d} {a : Ω → ℝ}
    {w : Ω → ℕ → Point d} (hX : Measurable X) (ha : Measurable a) (hw : Measurable w) :
    Measurable (fun y => fittedPriorDraw M (X y) (a y) (w y)) :=
  EvidenceRejection.measurable_first (S := fun y => {x | fittedCut M (X y) (a y) x}) hw
    (fun i => measurableSet_fittedCut M hX ha (hw.eval (a := i)))

/-- Conditional on any fixed fitting data with positive fitted mass, the
algorithm terminates almost surely and draws from the normalized prior cut. -/
theorem fittedPriorDraw_law (M : Model d) (X : Fin m → Point d) (a : ℝ)
    (hp : 0 < fittedMass M X a) :
    (∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => M.prior), ∃ i, fittedCut M X a (w i)) ∧
    MeasurePreserving (fittedPriorDraw M X a) (Measure.infinitePi fun _ : ℕ => M.prior)
      (massCutLaw M (fittedMass M X a)) := by
  have hs : MeasurableSet {x | fittedCut M X a x} :=
    measurableSet_fittedCut M measurable_const measurable_const measurable_id
  have hn : M.prior {x | fittedCut M X a x} ≠ 0 := by
    intro h
    have he := prior_fittedCut M X a
    rw [measureReal_def, h, ENNReal.toReal_zero] at he
    exact hp.ne he
  refine ⟨EvidenceRejection.ae_hit M.prior hs hn, ?_⟩
  have he : {x | M.mass x < fittedMass M X a} = {x | fittedCut M X a x} :=
    Set.ext fun x => (fittedCut_iff M X a x).symm
  rw [massCutLaw, he]
  exact EvidenceRejection.first_preserving M.prior hs hn

/-- A common full-measure set of fitting samples works at every positive
requested mass, in particular at every innovation time on a finite horizon. -/
theorem ae_fittedPriorDraw_law (M : Model d) (hm : 0 < m) :
    ∀ᵐ X ∂Measure.pi (fun _ : Fin m => M.prior), ∀ a : ℝ, 0 < a →
      (∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => M.prior), ∃ i, fittedCut M X a (w i)) ∧
      MeasurePreserving (fittedPriorDraw M X a) (Measure.infinitePi fun _ : ℕ => M.prior)
        (massCutLaw M (fittedMass M X a)) := by
  filter_upwards [ae_fittedMass_pos M hm] with X hX
  exact fun a ha => fittedPriorDraw_law M X a (hX a ha)

end NestedSampling
