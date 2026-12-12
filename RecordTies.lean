module

public import BirthMartingale
public import MetropolisBirth
public import PriorMass
public import ProposalDensity
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Independence.Basic

/-! # Equal masses among the initial and birth records -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NestedSampling
variable {d : ℕ}

/-- In a finite Metropolis walk the only possible endpoint in a fixed Lebesgue-null
set is the original seed. This includes any number of rejections. -/
theorem ae_metropolisKernel_pow_notMem_or_eq (D : SamplerData d)
    (level : ℝ) (m : ℕ) (x : Point d) (A : Set (Point d)) (hA : MeasurableSet A)
    (hn : volume A = 0) :
    ∀ᵐ y ∂(metropolisKernel D level ^ m) x, y ∉ A ∨ y = x := by
  have one (z : Point d) : ∀ᵐ u ∂metropolisKernel D level z, u ∉ A ∨ u = z := by
    have havoid : ∀ᵐ e ∂D.proposal, z + e ∉ A :=
      measure_eq_zero_iff_ae_notMem.mp (D.proposal_absolutelyContinuous ((measure_preimage_add volume z A).trans hn))
    have hpair : ∀ᵐ p ∂D.proposal.prod unitDraw, z + p.1 ∉ A :=
      (measurePreserving_fst (μ := D.proposal) (ν := unitDraw)).quasiMeasurePreserving.ae havoid
    change ∀ᵐ u ∂(D.proposal.prod unitDraw).map (attempt D level z), _
    apply (ae_map_iff (measurable_attempt D measurable_const measurable_const measurable_id).aemeasurable
      (hA.compl.union (measurableSet_singleton z))).mpr
    filter_upwards [hpair] with p hp
    dsimp only [attempt]
    split
    · exact Or.inl hp
    · exact Or.inr rfl
  induction m generalizing x with
  | zero =>
    change ∀ᵐ y ∂Measure.dirac x, _
    simp
  | succ m ih =>
    rw [pow_succ]
    apply Kernel.ae_comp_of_ae_ae (hA.compl.union (measurableSet_singleton x))
    filter_upwards [one x] with z hz
    filter_upwards [ih z] with y hy
    exact hy.elim Or.inl (fun heq => heq ▸ hz)

private theorem potential_eq_of_mass_eq (M : Model d) {x y : Point d} (h : M.mass x = M.mass y) :
    M.V x = M.V y :=
  le_antisymm (le_of_not_gt fun hlt => h.le.not_gt ((M.mass_lt_iff_potential_lt _ _).mpr hlt))
    (le_of_not_gt fun hlt => h.ge.not_gt ((M.mass_lt_iff_potential_lt _ _).mpr hlt))

/-- Under the row law, different initial labels have different masses. -/
theorem ae_injective_initial_mass (M : Model d) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, Function.Injective (fun i => M.mass (ω.1 i)) := by
  let P := Measure.pi (fun _ : Label n => M.prior)
  have hpair : ∀ᵐ xy ∂M.prior.prod M.prior, M.mass xy.1 ≠ M.mass xy.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (M.measurable_mass.comp measurable_fst)
      (M.measurable_mass.comp measurable_snd)).compl).mpr
    exact ae_of_all _ fun x => (measure_eq_zero_iff_ae_notMem.mp (M.prior_potential_level (M.V x))).mono
      fun _ hn heq => hn (potential_eq_of_mass_eq M heq.symm)
  have hind : iIndepFun (fun (i : Label n) (X : Label n → Point d) => X i) P :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hinit : ∀ᵐ X ∂P, Function.Injective (fun i => M.mass (X i)) := by
    suffices h : ∀ᵐ X ∂P, ∀ i j, i ≠ j → M.mass (X i) ≠ M.mass (X j) by
      exact h.mono fun X hX i j heq => by_contra fun hij => hX i j hij heq
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    have hp := (hind.indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    have hie (l : Label n) : P.map (fun X => X l) = M.prior := (measurePreserving_eval _ l).map_eq
    rw [hie i, hie j] at hp
    have h := ae_of_ae_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
      (hp ▸ hpair)
    exact h.mono fun X hX _ => hX
  exact (measurePreserving_fst (μ := P) (ν := Measure.infinitePi fun _ : ℕ => eventLaw M.toSamplerData n)
    ).quasiMeasurePreserving.ae hinit

/-- A deletion-history-measurable site retains the single-site property after the birth.
The hypothesis covers all live labels, so the survivor choice may depend on the deletion. -/
theorem ae_birth_eq_of_mass_eq_historySite (M : Model d) (n k : ℕ)
    (Z : Noise M.toSamplerData n → Point d) (hZ : Measurable[deletionSigma M.toSamplerData n k] Z)
    (hold : ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ i,
      M.mass (live M.toSamplerData n ω k i) = M.mass (Z ω) → live M.toSamplerData n ω k i = Z ω) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, M.mass (birth M.toSamplerData n ω (k+1)) = M.mass (Z ω) →
      birth M.toSamplerData n ω (k+1) = Z ω := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let H := ProofPlan.deletionHistory D n k
  let Y := fun ω => birth D n ω (k+1)
  have hmH : Measurable H := measurable_fst.prodMk
    ((Measurable.of_eval fun _ => measurable_snd.eval).prodMk ((measurable_pi_apply k).comp measurable_snd).fst)
  have hmY : Measurable Y := measurable_birth D n (k+1)
  obtain ⟨z, hz, heq⟩ := hZ.exists_eq_measurable_comp
  let bad : Set (ProofPlan.DeletionHistory D n k × Point d) :=
    {p | M.mass p.2 = M.mass (z p.1) ∧ p.2 ≠ z p.1}
  have mb : MeasurableSet bad := (measurableSet_eq_fun (M.measurable_mass.comp measurable_snd)
    (M.measurable_mass.comp (hz.comp measurable_fst))).inter
    (measurableSet_eq_fun measurable_snd (hz.comp measurable_fst)).compl
  let κ := condDistrib Y H μ
  have hsections : ∀ᵐ ω ∂μ, κ (H ω) (Prod.mk (H ω) ⁻¹' bad) = 0 := by
    filter_upwards [condDistrib_birth D n k, hold] with ω hcond hω
    apply measure_eq_zero_iff_ae_notMem.mpr
    change ∀ᵐ y ∂condDistrib Y H μ (H ω), _
    rw [show condDistrib Y H μ (H ω) = _ from hcond]
    apply Measure.ae_smul_measure
    apply ae_finsetSum_measure_iff.mpr
    intro a _
    let X := live D n ω k
    let i := victim D X (ω.2 k).1
    let j := i.succAbove a
    let A := {y | M.V y = M.V (Z ω)}
    have step := ae_metropolisKernel_pow_notMem_or_eq D (D.likelihood (X i)) D.T (X j) A
      (measurableSet_eq_fun M.V_smooth.continuous.measurable measurable_const)
      (M.volume_potential_level (M.V (Z ω)))
    have hZω : Z ω = z (H ω) := congrFun heq ω
    filter_upwards [step] with y hy
    intro hbad
    obtain ⟨hm, hne⟩ := hbad
    change M.mass y = M.mass (z (H ω)) at hm
    change y ≠ z (H ω) at hne
    rw [← hZω] at hm hne
    rcases hy with h | rfl
    · exact h (potential_eq_of_mass_eq M hm)
    · exact hne (hω j hm)
  have hbad : (μ.map (fun ω => (H ω, Y ω))) bad = 0 := by
    rw [← compProd_map_condDistrib hmH.aemeasurable hmY.aemeasurable, Measure.compProd_apply mb,
      lintegral_map (Kernel.measurable_kernel_prodMk_left mb) hmH]
    exact (lintegral_congr_ae hsections).trans (by simp)
  have hgood := ae_of_ae_map (hmH.prodMk hmY).aemeasurable (measure_eq_zero_iff_ae_notMem.mp hbad)
  filter_upwards [hgood] with ω hω
  have hZω : Z ω = z (H ω) := congrFun heq ω
  change M.mass (Y ω) = M.mass (Z ω) → Y ω = Z ω
  rw [hZω]
  exact fun h => by_contra fun hn => hω ⟨h, hn⟩

/-- Physical sites of all initial records and all newborns through event k, including the
post-replacement cloud. A copied birth adds another record at an existing site. -/
def recordedSites (D : SamplerData d) (n : ℕ) (ω : Noise D n) (k : ℕ) : Set (Point d) :=
  range ω.1 ∪ (fun j => birth D n ω (j+1)) '' Iio k

theorem recordedSites_succ (D : SamplerData d) (n : ℕ) (ω : Noise D n) (k : ℕ) :
    recordedSites D n ω (k+1) = insert (birth D n ω (k+1)) (recordedSites D n ω k) := by
  have hr : Iio (k+1) = insert k (Iio k) := by
    ext j
    change j < k+1 ↔ j = k ∨ j < k
    omega
  rw [recordedSites, hr,
    image_insert_eq, union_insert]
  rfl

theorem live_mem_recordedSites (D : SamplerData d) (n : ℕ) (ω : Noise D n) (k : ℕ) (i : Label n) :
    live D n ω k i ∈ recordedSites D n ω k := by
  induction k generalizing i with
  | zero => exact Or.inl ⟨i, rfl⟩
  | succ k ih =>
    rw [recordedSites_succ]
    simp only [live, Function.update_apply]
    split
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (ih i)

private theorem measurable_birth_completed (D : SamplerData d) (n k : ℕ) :
    Measurable[completedFiltration D n (k+1)] (fun ω => birth D n ω (k+1)) := by
  have hX := (measurable_live_deletionHistory D n k).mono (deletionSigma_le_completed_succ D n k) le_rfl
  have he : Measurable[completedFiltration D n (k+1)] (fun ω : Noise D n => ω.2 k) :=
    ((measurable_pi_apply (Fin.last k)).comp measurable_snd).comp
      (comap_measurable (completedHistory D n (k+1)))
  exact @measurable_eventBirth d n (Noise D n) (completedFiltration D n (k+1))
    D _ _ _ hX he ((measurable_victim D n).comp (hX.prodMk he.fst))

/-- On one event of full row probability, at every finite stage, two historical
records with the same mass occupy the same physical site. -/
theorem ae_injOn_mass_recordedSites (M : Model d) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k, InjOn M.mass (recordedSites M.toSamplerData n ω k) := by
  let D := M.toSamplerData
  apply ae_all_iff.mpr
  intro k
  induction k with
  | zero =>
    filter_upwards [ae_injective_initial_mass M n] with ω hω
    change InjOn M.mass (range ω.1 ∪ (fun j => birth D n ω (j+1)) '' Iio 0)
    rw [show Iio (0 : ℕ) = ∅ from Iio_bot, image_empty, union_empty]
    exact Function.Injective.injOn_range (f := ω.1) (g := M.mass) hω
  | succ k ih =>
    have extend (Z : Noise D n → Point d) (hZ : Measurable[deletionSigma D n k] Z)
        (hm : ∀ ω, Z ω ∈ recordedSites D n ω k) :
        ∀ᵐ ω ∂runLaw D n, M.mass (birth D n ω (k+1)) = M.mass (Z ω) →
          birth D n ω (k+1) = Z ω :=
      ae_birth_eq_of_mass_eq_historySite M n k Z hZ (ih.mono fun ω h i =>
        h (live_mem_recordedSites D n ω k i) (hm ω))
    have hini (i : Label n) := extend (fun ω => ω.1 i) (by
      change Measurable[deletionSigma D n k] ((fun h : ProofPlan.DeletionHistory D n k => h.1 i) ∘
        ProofPlan.deletionHistory D n k)
      exact ((measurable_pi_apply i).comp measurable_fst).comp (comap_measurable _))
      (fun _ => Or.inl ⟨i, rfl⟩)
    have hbirth (j : Fin k) := extend (fun ω => birth D n ω (j.val+1))
      ((measurable_birth_completed D n j.val).mono
        (((completedFiltration D n).mono j.isLt).trans (completed_le_deletionSigma D n k)) le_rfl)
      (fun _ => Or.inr ⟨j.val, j.isLt, rfl⟩)
    filter_upwards [ih, ae_all_iff.mpr hini, ae_all_iff.mpr hbirth] with ω hinj hinit hborn
    rw [recordedSites_succ]
    have ha (x) (hx : x ∈ recordedSites D n ω k) :
        M.mass (birth D n ω (k+1)) = M.mass x → birth D n ω (k+1) = x := by
      rcases hx with ⟨i, rfl⟩ | ⟨j, hj, rfl⟩
      · exact hinit i
      · exact hborn ⟨j, hj⟩
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hx.trans hy.symm
    · exact hx.trans (ha y hy (hx ▸ hxy))
    · exact (ha x hx (hy ▸ hxy.symm)).symm.trans hy.symm
    · exact hinj hx hy hxy

end NestedSampling
