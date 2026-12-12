module

public import GeneratorWordClosure
public import KernelContinuity
public import WordApproximation

/-! # Physical trace continuity away from inherited strict cuts (G4.36–41) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d m : ℕ}

/-- All strict comparisons agree with the reference mass. In particular,
equality belongs to the larger-mass side, even for coincident cuts. -/
def sameWordCuts (S : Set ℝ) (a b : ℝ) : Prop :=
  ∀ c ∈ S, (b < c ↔ a < c)

private theorem ae_avoid_cuts (M : Model d) (x : Point d) {S : Set ℝ} (hS : S.Finite) :
    ∀ᵐ e ∂M.proposal, M.mass (x+e) ∉ S := by
  have h := (ae_ball_iff hS.countable).mpr (fun c (_ : c ∈ S) => ae_proposal_mass_ne M x c)
  filter_upwards [h] with e he
  exact fun hc => he _ hc rfl

private theorem eventually_sameWordCuts {S : Set ℝ} (hS : S.Finite) {a : ℝ} (ha : a ∉ S) :
    ∀ᶠ b in 𝓝 a, sameWordCuts S a b := by
  apply (eventually_all_finite hS).mpr
  intro c hc
  rcases lt_or_gt_of_ne (show a ≠ c from fun h => ha (h ▸ hc)) with h | h
  · filter_upwards [gt_mem_nhds h] with b hb
    exact iff_of_true hb h
  · filter_upwards [lt_mem_nhds h] with b hb
    exact iff_of_false (not_lt.mpr (le_of_lt hb)) h.not_gt

/-- A bounded continuous representative for each strict comparison pattern.
Representatives can differ across patterns. -/
def ContinuousOnWordCuts (M : Model d) (S : Set ℝ) (B : ℝ) (f : Point d → ℝ) : Prop :=
  ∀ a : ℝ, ∃ h : Point d → ℝ, Continuous h ∧ (∀ x, |h x| ≤ B) ∧
    ∀ x, sameWordCuts S a (M.mass x) → f x = h x

theorem ContinuousOnWordCuts.continuousAt {M : Model d} {S : Set ℝ} {B : ℝ} {f : Point d → ℝ}
    (h : ContinuousOnWordCuts M S B f) (hS : S.Finite) {x : Point d} (hx : M.mass x ∉ S) :
    ContinuousAt f x := by
  obtain ⟨g,hg,_,he⟩ := h (M.mass x)
  apply hg.continuousAt.congr_of_eventuallyEq
  filter_upwards [M.continuous_mass.continuousAt.eventually (eventually_sameWordCuts hS hx)]
    with y hy
  exact he y hy

/-- In an accepted move the physical destination avoids all fixed cuts almost
surely. In a rejection use the representative of the seed itself. This keeps
the full holding term through every iteration, including all-rejection paths. -/
theorem ContinuousOnWordCuts.attempt {M : Model d} {S : Set ℝ} {B : ℝ} {f : Point d → ℝ}
    (h : ContinuousOnWordCuts M S B f) (hS : S.Finite) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (q : ℝ) : ContinuousOnWordCuts M S B (attemptTest M q f) := by
  intro a
  obtain ⟨g,hg,bg,he⟩ := h a
  let A (x e : Point d) := massAcceptance M q x (x+e)
  let J (x e : Point d) := A x e * f (x+e) + (1-A x e) * g x
  have bJ (x e) : ‖J x e‖ ≤ B := by
    have hA : A x e ∈ Icc 0 1 := massAcceptance_mem_Icc ..
    rw [Real.norm_eq_abs]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hA.1,abs_of_nonneg (sub_nonneg.mpr hA.2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hb _) hA.1)
      (mul_le_mul_of_nonneg_left (bg _) (sub_nonneg.mpr hA.2))).trans_eq (by ring)
  refine ⟨fun x => ∫ e, J x e ∂M.proposal, ?_, fun x => ?_, fun x hx => ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply continuousAt_of_dominated (bound := fun _ => B)
    · apply Eventually.of_forall
      intro y
      have hm := M.measurable_mass
      have hp := M.p_smooth.continuous.measurable
      have hA : Measurable (A y) := by
        unfold A massAcceptance
        exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
      exact ((hA.mul (hf.comp (measurable_const.add measurable_id))).add
        ((measurable_const.sub hA).mul measurable_const)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => ae_of_all _ (bJ y)
    · exact integrable_const _
    · filter_upwards [ae_avoid_cuts M x hS, ae_proposal_mass_ne M x q] with e hcut hq
      have hy : Continuous (fun y : Point d => y+e) := continuous_id.add continuous_const
      have hm := M.continuous_mass.comp hy
      have hA : ContinuousAt (fun y => A y e) x := by
        rcases lt_or_gt_of_ne hq with hl | hr
        · have hc : Continuous (fun y => min 1 (M.p (y+e) / M.p y)) :=
            continuous_const.min ((M.p_smooth.continuous.comp hy).div
              M.p_smooth.continuous (fun y => (M.p_pos y).ne'))
          apply hc.continuousAt.congr_of_eventuallyEq
          filter_upwards [hm.continuousAt.eventually_lt continuousAt_const hl] with y hy
          exact ite_eq_left (show M.mass (y+e) < q from hy)
        · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
          filter_upwards [continuousAt_const.eventually_lt hm.continuousAt hr] with y hy
          exact ite_eq_right (show ¬M.mass (y+e) < q from hy.not_gt)
      exact (hA.mul ((h.continuousAt hS hcut).comp (f := fun y : Point d => y+e) hy.continuousAt)).add
        ((continuousAt_const.sub hA).mul hg.continuousAt)
  · simpa using norm_integral_le_of_norm_le_const (μ := M.proposal) (f := J x) (ae_of_all _ (bJ x))
  · rw [attemptTest_eq_integral]
    exact integral_congr_ae (ae_of_all _ fun e => by simp only [attemptPayoff,J,A,he x hx])

theorem ContinuousOnWordCuts.cut {M : Model d} {S : Set ℝ} {B : ℝ} {f : Point d → ℝ}
    (h : ContinuousOnWordCuts M S B f) {q : ℝ} (hq : q ∈ S) :
    ContinuousOnWordCuts M S B (cutTest M q f) := by
  intro a
  obtain ⟨g,hg,bg,he⟩ := h a
  by_cases ha : a < q
  · refine ⟨g,hg,bg,fun x hx => ?_⟩
    simp only [cutTest, ite_eq_left ((hx q hq).mpr ha), he x hx]
  · refine ⟨fun _ => 0,continuous_const,fun x => ?_,fun x hx => ?_⟩
    · rw [abs_zero]; exact (abs_nonneg _).trans (bg x)
    · exact ite_eq_right (mt (hx q hq).mp ha)

theorem continuousOnWordCuts_wordTest (M : Model d) {S : Set ℝ} (hS : S.Finite)
    {f : Point d → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (w : List WordOp) (hw : ∀ op ∈ w, (op.cutoff:ℝ) ∈ S) :
    ContinuousOnWordCuts M S B (wordTest M f w) := by
  induction w with
  | nil => exact fun _ => ⟨f,hf,hb,fun _ _ => rfl⟩
  | cons op w ih =>
    have h := ih (fun v hv => hw v (List.mem_cons_of_mem op hv))
    have hq := hw op List.mem_cons_self
    cases op with
    | cut q => exact h.cut hq
    | inflow q =>
      obtain ⟨hm,b⟩ := wordTest_measurable_bound M hf.measurable hb w
      have hi (l : ℕ) : ContinuousOnWordCuts M S B ((attemptTest M q)^[l] (wordTest M f w)) := by
        induction l with
        | zero => exact h
        | succ l ih =>
          rw [Function.iterate_succ_apply']
          exact ih.attempt hS (measurable_iterate_attemptTest M q l hm)
            (abs_iterate_attemptTest_le M q l b) q
      exact (hi M.T).cut hq

/-- Explicit finite exceptional mass set of a represented word. -/
def wordCutMasses (w : List WordOp) : Finset ℝ := by
  classical
  exact (w.map fun op => (op.cutoff:ℝ)).toFinset

/-- Any fixed finite expansion has a continuous physical representative on
each comparison pattern. No leaf smoothness beyond continuity is needed. -/
theorem HasPhysicalWordExpansion.continuousOnWordCuts (M : Model d)
    {F : Fin m → Point d → ℝ} (hF : ∀ i, Continuous (F i))
    (bF : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C)
    {S : Set ℝ} {k : ℕ} {B : ℝ} {g : Point d → ℝ}
    (hg : HasPhysicalWordExpansion M F S k B g) (hS : S.Finite) :
    ∃ C, ContinuousOnWordCuts M S C g := by
  classical
  obtain ⟨p,j,w,c,_,hw,_,rfl⟩ := hg
  choose b hb using bF
  refine ⟨∑ i, |c i| * b (j i), fun a => ?_⟩
  choose f hf bf he using fun i => continuousOnWordCuts_wordTest M hS (hF (j i))
    (hb (j i)) (w i) (hw i) a
  refine ⟨fun x => ∑ i, c i * f i x, by fun_prop, fun x => ?_, fun x hx => ?_⟩
  · refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bf i x) (abs_nonneg _)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he _ x hx]

private theorem continuousAt_tau_continuous (M : Model d) {f : Point d → ℝ}
    (hf : Continuous f) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun b : ℝ => tau M b f) a := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  apply (isOpen_Ioo.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨a,ha⟩ : Ioo (0:ℝ) 1))).mp
  simpa only [Function.comp_def, M.tau_eq_massAngularTrace hm] using
    (M.continuous_massAngularTrace hm hf).continuousAt (x := (⟨a,ha⟩ : Ioo (0:ℝ) 1))

private theorem tau_eq_of_sameWordCuts (M : Model d) {S : Set ℝ} {a b : ℝ}
    {f g : Point d → ℝ} (he : ∀ x, sameWordCuts S a (M.mass x) → f x = g x)
    (hb : b ∈ Ioo (0:ℝ) 1) (h : sameWordCuts S a b) : tau M b f = tau M b g := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  let v : Ioo (0:ℝ) 1 := ⟨b,hb⟩
  change tau M v f = tau M v g
  rw [M.tau_eq_massAngularTrace hm, M.tau_eq_massAngularTrace hm]
  exact M.massAngularTrace_congr hm v fun x (hx : M.mass x = b) => he x (hx.symm ▸ h)

theorem ContinuousOnWordCuts.continuousAt_tau {M : Model d} {S : Set ℝ} {B : ℝ}
    {g : Point d → ℝ} (hg : ContinuousOnWordCuts M S B g) (hS : S.Finite)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hnot : a ∉ S) :
    ContinuousAt (fun b : ℝ => tau M b g) a := by
  obtain ⟨f,hf,_,he⟩ := hg a
  apply (continuousAt_tau_continuous M hf ha).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ha, eventually_sameWordCuts hS hnot] with b hb h
  exact tau_eq_of_sameWordCuts M he hb h

/-- G4.39. At an inherited strict cut the actual trace is the limit from the
larger-mass side. Coincident cuts all retain the strict value at equality. -/
theorem ContinuousOnWordCuts.continuousWithinAt_tau_right {M : Model d} {S : Set ℝ} {B : ℝ}
    {g : Point d → ℝ} (hg : ContinuousOnWordCuts M S B g) (hS : S.Finite)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    ContinuousWithinAt (fun b : ℝ => tau M b g) (Ici a) a := by
  obtain ⟨f,hf,_,he⟩ := hg a
  have ht : ∀ᶠ b in 𝓝[Ici a] a, sameWordCuts S a b := by
    apply (eventually_all_finite hS).mpr
    intro c _
    rcases lt_or_ge a c with h | h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with b hb
      exact iff_of_true hb h
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact iff_of_false (not_lt.mpr (h.trans hb)) (not_lt.mpr h)
  apply (continuousAt_tau_continuous M hf ha).continuousWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ha),ht] with b hb h
  exact tau_eq_of_sameWordCuts M he hb h

theorem continuousAt_tau_wordTest (M : Model d) {f : Point d → ℝ} (hf : Continuous f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (w : List WordOp) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hnot : a ∉ wordCutMasses w) : ContinuousAt (fun b : ℝ => tau M b (wordTest M f w)) a := by
  have hS := (wordCutMasses w).finite_toSet
  have hw (op) (hop : op ∈ w) : (op.cutoff:ℝ) ∈ wordCutMasses w := by
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨op,hop,rfl⟩)
  exact (continuousOnWordCuts_wordTest M hS hf hb w hw).continuousAt_tau hS ha hnot

theorem HasPhysicalWordExpansion.continuousAt_tau (M : Model d)
    {F : Fin m → Point d → ℝ} (hF : ∀ i, Continuous (F i))
    (bF : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C)
    {S : Set ℝ} {k : ℕ} {B : ℝ} {g : Point d → ℝ}
    (hg : HasPhysicalWordExpansion M F S k B g) (hS : S.Finite)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hnot : a ∉ S) :
    ContinuousAt (fun b : ℝ => tau M b g) a := by
  obtain ⟨_,h⟩ := hg.continuousOnWordCuts M hF bF hS
  exact h.continuousAt_tau hS ha hnot

/-- G4.41, with the finite exceptional set supplied by the fixed expansion.
No endpoint trace is used at time zero. -/
theorem ae_continuousAt_tau_of_mem_physicalWordSpan (M : Model d)
    {F : Fin m → Point d → ℝ} (hF : ∀ i, Continuous (F i))
    (bF : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C)
    {g : Point d → ℝ} (hg : g ∈ physicalWordSpan M F) (H : ℝ) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 H), ContinuousAt (fun v : ℝ => tau M v g) (r s) := by
  obtain ⟨S,k,B,he⟩ := (mem_physicalWordSpan_iff_hasPhysicalWordExpansion M).mp hg
  have hE : (r ⁻¹' (S : Set ℝ)).Finite := S.finite_toSet.preimage
    (show Function.Injective r from fun _ _ h => neg_injective (Real.exp_injective h)).injOn
  have hnull : ∀ᵐ s ∂volume, r s ∉ (S : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (hE.countable.measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hnull] with s hs h
  exact he.continuousAt_tau M hF bF S.finite_toSet
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs.1)⟩ h

end NestedSampling
