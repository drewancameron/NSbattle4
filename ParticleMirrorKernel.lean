module

public import ParticleMirrorRank
public import RankKernels

/-! # The physical reflection schedule

The target interval is half open. Its reflection preserves the law
obtained from open-interval volume. The measurable lift realizes the
attempted rank even at the minimum and at prior-null seeds. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview
variable {d : ℕ} (M : Model d)

private abbrev MirrorInterval := Ico (0:ℝ) 1

private def projectRank (x : ℝ) : MirrorInterval :=
  if h : x ∈ Ico (0:ℝ) 1 then ⟨x,h⟩ else ⟨0,le_rfl,zero_lt_one⟩

private theorem measurable_projectRank : Measurable projectRank := by
  apply Measurable.subtype_mk
  have he : (fun x => (projectRank x : ℝ)) = (Ico (0:ℝ) 1).indicator id := by
    funext x
    by_cases h : x ∈ Ico (0:ℝ) 1 <;> simp [projectRank,h]
  change Measurable (fun x => (projectRank x : ℝ))
  rw [he]
  exact measurable_id.indicator measurableSet_Ico

private theorem projectRank_eq {x : ℝ} (h : x ∈ Ico (0:ℝ) 1) :
    (projectRank x : ℝ) = x := by simp [projectRank,h]

private def reflect (x : MirrorInterval) : MirrorInterval :=
  ⟨mirrorRank x,mirrorRank_mem x.2⟩

private theorem measurable_reflect : Measurable reflect :=
  (measurable_mirrorRank.comp measurable_subtype_coe).subtype_mk

private theorem reflect_involutive : Function.Involutive reflect :=
  fun x => Subtype.ext (mirrorRank_mirrorRank x.2)

private theorem reflect_preserving :
    let μ := (volume.restrict (Ioo (0:ℝ) 1)).map projectRank
    μ.map reflect = μ := by
  let f := fun x : ℝ => 1-x
  let U := Ioo (0:ℝ) 1
  have hf : Measurable f := measurable_const.sub measurable_id
  have hu : f ⁻¹' U = U := by
    ext x
    simp only [mem_preimage,U,f,mem_Ioo]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have hp : (volume.restrict U).map f = volume.restrict U := by
    have he := Measure.restrict_map (μ := volume) hf (show MeasurableSet U from measurableSet_Ioo)
    rw [hu,show volume.map f = volume from (volume.measurePreserving_sub_left 1).map_eq] at he
    exact he.symm
  intro μ
  have he : reflect ∘ projectRank =ᵐ[volume.restrict U] projectRank ∘ f := by
    filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_Ioo)] with x hx
    have hh : f x ∈ U := by rwa [← mem_preimage,hu]
    apply Subtype.ext
    change mirrorRank (projectRank x) = (projectRank (f x) : ℝ)
    rw [projectRank_eq ⟨hx.1.le,hx.2⟩,projectRank_eq ⟨hh.1.le,hh.2⟩,mirrorRank_of_ne hx.1.ne']
  unfold μ
  rw [Measure.map_map measurable_reflect measurable_projectRank,Measure.map_congr he,
    ← Measure.map_map measurable_projectRank hf,hp]

private theorem reflect_reversible :
    (Kernel.deterministic reflect measurable_reflect).IsReversible
      ((volume.restrict (Ioo (0:ℝ) 1)).map projectRank) := by
  let μ := (volume.restrict (Ioo (0:ℝ) 1)).map projectRank
  have h (A B : Set MirrorInterval) (_ha : MeasurableSet A) (hb : MeasurableSet B) :
      (∫⁻ x in A, Kernel.deterministic reflect measurable_reflect x B ∂μ) =
        μ (reflect ⁻¹' B ∩ A) := by
    have he (x) : Kernel.deterministic reflect measurable_reflect x B =
        (reflect ⁻¹' B).indicator (fun _ => 1) x := by
      rw [Kernel.deterministic_apply' measurable_reflect x hb]
      rfl
    simp only [he,lintegral_indicator_fun_one (measurable_reflect hb),
      Measure.restrict_apply (measurable_reflect hb)]
  intro A B hA hB
  rw [h A B hA hB,h B A hB hA]
  have he : μ (reflect ⁻¹' (reflect ⁻¹' B ∩ A)) = μ (reflect ⁻¹' B ∩ A) := by
    rw [← Measure.map_apply measurable_reflect ((measurable_reflect hB).inter hA),
      show μ.map reflect = μ from reflect_preserving]
  rw [preimage_inter,← preimage_comp,reflect_involutive.comp_self,preimage_id,inter_comm] at he
  exact he.symm

theorem mirror_exists :
    ∃ S : RefreshSchedule M, S.Reversible ∧ ∀ i x,
      (S.kernel i x).map M.mass = Measure.dirac (mirrorRank (M.mass x)) := by
  have : StandardBorelSpace MirrorInterval := measurableSet_Ico.standardBorel
  let L := fun z : MirrorInterval => 1 - (z:ℝ)
  have hs : SurjOn projectRank (Ico (0:ℝ) 1) univ :=
    fun y _ => ⟨y,y.2,Subtype.ext (projectRank_eq y.2)⟩
  have hl : Measurable L := measurable_const.sub measurable_subtype_coe
  have ho : StrictAntiOn (L ∘ projectRank) (Ico (0:ℝ) 1) := by
    intro x hx y hy hxy
    simp only [Function.comp_apply,L,projectRank_eq hx,projectRank_eq hy]
    exact sub_lt_sub_left hxy _
  obtain ⟨S,P,he,hr,hrev,_⟩ := RankPresentation.quantile_record_clt M projectRank
    measurable_projectRank hs L hl (fun z => sub_nonneg.mpr z.2.2.le) ho
    (fun _ => Kernel.deterministic reflect measurable_reflect)
    (fun _ => inferInstance) (fun _ => reflect_reversible)
  have hm (x) : (P.encode x : ℝ) = M.mass x := by
    rw [he]
    exact projectRank_eq ⟨ENNReal.toReal_nonneg,M.mass_lt_one _⟩
  refine ⟨S,hrev,fun i x => ?_⟩
  have h := congrArg (Measure.map (fun z : MirrorInterval => (z:ℝ)))
    (P.realizes_kernel_map hr i x)
  rw [Measure.map_map measurable_subtype_coe P.measurable_encode,
    Kernel.deterministic_apply,Measure.map_dirac' measurable_subtype_coe] at h
  rw [show (fun z : MirrorInterval => (z:ℝ)) ∘ P.encode = M.mass from funext hm] at h
  exact h.trans (congrArg Measure.dirac (congrArg mirrorRank (hm x)))

def mirrorSchedule := (mirror_exists M).choose

theorem mirrorSchedule_reversible : (mirrorSchedule M).Reversible :=
  (mirror_exists M).choose_spec.1

theorem mirrorSchedule_map (i : Fin M.T) (x : Point d) :
    ((mirrorSchedule M).kernel i x).map M.mass = Measure.dirac (mirrorRank (M.mass x)) :=
  (mirror_exists M).choose_spec.2 i x

theorem mirrorSchedule_rank (i : Fin M.T) (x : Point d) :
    ∀ᵐ y ∂(mirrorSchedule M).kernel i x, M.mass y = mirrorRank (M.mass x) := by
  apply ae_of_ae_map M.measurable_mass.aemeasurable (p := fun z => z = mirrorRank (M.mass x))
  rw [mirrorSchedule_map]
  simp

/-- The strict destination test acts exactly at every seed. -/
theorem mirrorProduct (hT : M.T = 1) (a : ℝ) (f : ℝ → ℝ) (_hf : Measurable f)
    {B : ℝ} (_hb : ∀ z ∈ Ico (0:ℝ) 1, |f z| ≤ B) (x : Point d) :
    refreshProduct M (mirrorSchedule M).moves a (fun y => f (M.mass y)) x =
      if mirrorRank (M.mass x) < a then f (mirrorRank (M.mass x)) else f (M.mass x) := by
  obtain ⟨K,hK⟩ := List.length_eq_one_iff.mp ((mirrorSchedule M).length_moves.trans hT)
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp (show K ∈ (mirrorSchedule M).moves by simp [hK])
  rw [hK,← hi]
  have := (mirrorSchedule M).markov i
  change (∫ y, if M.mass y < a then f (M.mass y) else f (M.mass x)
    ∂(mirrorSchedule M).kernel i x) = _
  rw [integral_congr_ae (show (fun y => if M.mass y < a then f (M.mass y) else f (M.mass x))
      =ᵐ[(mirrorSchedule M).kernel i x] (fun _ => if mirrorRank (M.mass x) < a
      then f (mirrorRank (M.mass x)) else f (M.mass x)) from by
        filter_upwards [mirrorSchedule_rank M i x] with y hy
        simp only [hy]),integral_const,probReal_univ,one_smul]

end ParticleReview
