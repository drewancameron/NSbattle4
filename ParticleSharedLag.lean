module

public import ParticleSharedCoupling

/-! # A deterministic deadline after a positive binary deletion

After the first positive deletion all later deletions pay one if cuts
do not increase. The exact volume differences telescope. For a direct
history the weak rank inequality for births suffices, even at a tied
seed or on a section of zero passing mass. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Shared
open Menu Pool Location

variable {X : Type}

/-- Count only the events after the first k deletions. The positive
payment already made within those first k is unnecessary in the bound. -/
theorem lag (z L : X → ℝ) {n k j : ℕ} {P : Location.History X n} {δ : ℝ}
    (hδ : 0 < δ) (hpaid : Slice.paid z L P k) (hbinary : ∀ x, L x = 0 ∨ L x = 1)
    (ho : ∀ x y, z x ≤ z y → L y ≤ L x)
    (hmono : Antitone (fun i => Pool.cut z (P i).1 (P i).2.1))
    (hkj : k ≤ j) (hgap : 1 < δ * (Real.exp (((j:ℝ) - k) / population n) - 1)) :
    Location.History.gap z L δ n j P < 0 := by
  obtain ⟨r,hr,hpos⟩ := hpaid
  let v := fun i => (P i).1 (victimRank z (P i).1 (P i).2.1)
  have hv : L (v r) = 1 := (hbinary _).resolve_left (ne_of_gt hpos)
  have h0 (x) : 0 ≤ L x := by rcases hbinary x with h|h <;> simp [h]
  have hu (x) : L x ≤ 1 := by rcases hbinary x with h|h <;> simp [h]
  have hd : remainingWeight n k - remainingWeight n j ≤ History.deadSum z L n j P := by
    let d := fun i => eventWeight n (i+1) * L (v i)
    have ht : (∑ i ∈ Finset.Ico k j, d i) = ∑ i ∈ Finset.Ico k j, eventWeight n (i+1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hl := ho (v i) (v r) (hmono (hr.le.trans (Finset.mem_Ico.mp hi).1))
      have hi' := le_antisymm (hu (v i)) (hv.symm.trans_le hl)
      simp only [d,hi',mul_one]
    rw [Finset.sum_Ico_eq_sub d hkj,
      Finset.sum_Ico_eq_sub (fun i => eventWeight n (i+1)) hkj,
      sum_eventWeight,sum_eventWeight] at ht
    have hsum : 0 ≤ ∑ i ∈ Finset.range k, d i :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (eventWeight_succ_pos _ _).le (h0 _)
    change _ ≤ ∑ i ∈ Finset.range j, d i
    linarith
  have hlive : History.liveMean L n j P ≤ 1 := by
    rw [History.liveMean,div_le_iff₀ (by positivity)]
    simpa [Label] using Finset.sum_le_sum (s := Finset.univ) (f := fun i => L ((P j).1 i))
      (g := fun _ => (1:ℝ)) (fun _ _ => hu _)
  have hweight : remainingWeight n j * Real.exp (((j:ℝ) - k) / population n) =
      remainingWeight n k := by
    unfold remainingWeight population
    rw [← Real.exp_add, ← add_div]
    congr 2
    ring
  have hj : 0 < remainingWeight n j := Real.exp_pos _
  refine sub_neg.mpr ((mul_le_of_le_one_right hj.le hlive).trans_lt
    (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hd hδ.le)))
  have h := mul_lt_mul_of_pos_left hgap hj
  rw [mul_one,mul_left_comm, mul_sub,hweight,mul_one] at h
  exact h

variable {Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {z : X → ℝ}
    {F : ℝ → X → Ω → X}

/-- At a fixed event the current cloud is read before the fresh block.
The exceptional set of birth noise may depend on both seed and cut. -/
private theorem next_cloud_le (π : Measure X) [IsProbabilityMeasure π]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hs : ∀ a x, z x ≤ a → ∀ᵐ y ∂μ.map (F a x), z y ≤ a)
    (n k : ℕ) (i : Label n) :
    ∀ᵐ ζ ∂Pool.directLaw π μ n, z ((Pool.directHistory z F n ζ (k+1)).1 i) ≤
      Pool.cut z (Pool.directHistory z F n ζ k).1 (Pool.directHistory z F n ζ k).2.1 := by
  let E (t : Slice.Past X n k × Pool.DirectEvent Ω n) :=
    z ((Pool.directUpdate z F k t.1.2 t.2).1 i) ≤ Pool.cut z t.1.2 t.2.1
  have hm : MeasurableSet {t | E t} := measurableSet_le
    (hz.comp ((Pool.measurable_directUpdate hz hF n k).comp
      (measurable_fst.snd.prodMk measurable_snd)).fst.eval)
    ((Growing.measurable_input hz n).comp (measurable_fst.snd.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.fst))).fst
  have hf : Measurable (fun ζ : Pool.DirectNoise X Ω n => (Slice.past z F k ζ, ζ.2 k)) :=
    (Slice.measurable_past hz hF n k).prodMk measurable_snd.eval
  refine ae_of_ae_map (p := E) hf.aemeasurable ?_
  rw [Slice.past_fresh π μ hz hF n k, Measure.ae_prod_iff_ae_ae hm]
  refine ae_of_all _ fun t => ?_
  unfold Pool.directEventLaw
  have ht := hm.preimage (measurable_prodMk_left (x := t))
  refine (Measure.ae_prod_iff_ae_ae ht).mpr (ae_of_all _ fun o => ?_)
  refine (Measure.ae_prod_iff_ae_ae (ht.preimage (measurable_prodMk_left (x := o)))).mpr
    (ae_of_all _ fun j => ?_)
  let v := victimRank z t.2 o
  let x := t.2 (v.succAbove j)
  let a := Pool.cut z t.2 o
  have hx : z x ≤ a := Slice.le_cut z t.2 o _
  have hf' : Measurable (F a x) :=
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  filter_upwards [ae_of_ae_map hf'.aemeasurable (hs a x hx)] with e he
  change z (Function.update t.2 v (F a x e) i) ≤ a
  rw [Function.update_apply]
  split
  · exact he
  · exact Slice.le_cut z t.2 o i

/-- Every realised cut on one probability-one event, including ties. -/
theorem antitone_cuts (π : Measure X) [IsProbabilityMeasure π]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hs : ∀ a x, z x ≤ a → ∀ᵐ y ∂μ.map (F a x), z y ≤ a) (n : ℕ) :
    ∀ᵐ ζ ∂Pool.directLaw π μ n, Antitone (fun i =>
      Pool.cut z (Pool.directHistory z F n ζ i).1 (Pool.directHistory z F n ζ i).2.1) := by
  filter_upwards [ae_all_iff.mpr fun k => ae_all_iff.mpr
    (next_cloud_le π μ hz hF hs n k)] with ζ hζ
  exact antitone_nat_of_succ_le fun k => hζ k _

variable {W U V : Type} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X} {ρ : Measure U} {ν : Measure V}
    (S : Draws D Q z ρ ν)

/-- The null section retains a weakly eligible seed. On every other
section a strict redraw is below the cut almost surely. -/
theorem Draws.exact_support (a : ℝ) (x : X) (hx : z x ≤ a) :
    ∀ᵐ y ∂(ρ.prod unitDraw).map (exactDraw S.d S.G a x), z y ≤ a := by
  rw [ae_map_iff (measurable_exactDraw_right S.md S.mG a x).aemeasurable
    (measurableSet_le S.rank measurable_const)]
  have hm : MeasurableSet {e | z (exactDraw S.d S.G a x e) ≤ a} :=
    measurableSet_le (S.rank.comp (measurable_exactDraw_right S.md S.mG a x)) measurable_const
  refine (Measure.ae_prod_iff_ae_ae hm).mpr (ae_of_all _ fun u => ?_)
  let w := S.d x u
  refine ae_of_ae_map (p := fun y => z y ≤ a) (measurable_draw S.mG w a x).aemeasurable ?_
  have hnot : MeasurableSet {y | ¬ z y ≤ a} := (measurableSet_le S.rank measurable_const).compl
  rw [S.redraw,ae_iff,Slice.exact_apply _ S.rank _ _ hnot]
  have he : {y | z y < a} ∩ {y | ¬ z y ≤ a} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => h.2 h.1.le
  split
  · exact Set.indicator_of_notMem (show x ∉ {y | z y ≤ a}ᶜ from fun hn => hn hx) _
  · rw [he,measure_empty,mul_zero]

theorem Draws.antitone [IsProbabilityMeasure ρ] (π : Measure X) [IsProbabilityMeasure π] (n : ℕ) :
    ∀ᵐ ζ ∂Pool.directLaw π (ρ.prod unitDraw) n, Antitone (fun i =>
      Pool.cut z (Pool.directHistory z (exactDraw S.d S.G) n ζ i).1
        (Pool.directHistory z (exactDraw S.d S.G) n ζ i).2.1) :=
  antitone_cuts π (ρ.prod unitDraw) S.rank (measurable_exactDraw S.md S.mG) S.exact_support n

/-- The finite-pool rule has the stronger pathwise property because every
winning vote is either the parent or an actual strict pass. -/
theorem Draws.antitone_pool (m n : ℕ) (ζ : Pool.DirectNoise X (U × Pool.Block V m) n) :
    Antitone (fun i =>
      Pool.cut z (Pool.directHistory z (Pool.auxiliary m z S.d S.g) n ζ i).1
        (Pool.directHistory z (Pool.auxiliary m z S.d S.g) n ζ i).2.1) := by
  refine antitone_nat_of_succ_le fun i => ?_
  let H := Pool.directHistory z (Pool.auxiliary m z S.d S.g) n ζ
  let Y := (H i).1
  let e := ζ.2 i
  let a := Pool.cut z Y e.1
  let v := victimRank z Y e.1
  let x := Y (v.succAbove e.2.1)
  have h (j : Label n) : z ((H (i+1)).1 j) ≤ a := by
    change z (Function.update Y v (Pool.auxiliary m z S.d S.g a x e.2.2) j) ≤ a
    rw [Function.update_apply]
    split
    · unfold auxiliary
      rcases pick_eq z a x (S.g (S.d x e.2.2.1) ∘ e.2.2.2.1) e.2.2.2.2 with he|⟨r,hr,he⟩
      · exact (congrArg z he).trans_le (Slice.le_cut z Y e.1 _)
      · exact (congrArg z he).trans_le hr.le
    · exact Slice.le_cut z Y e.1 j
  exact h (victimRank z (H (i+1)).1 (H (i+1)).2.1)

end ParticleReview.Shared
