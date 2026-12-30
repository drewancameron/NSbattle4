module

public import ParticleGrowingTransfer

/-! # Diagonal comparison through the uncapped first hit

Fix a population before choosing a finite comparison horizon. The reference
index is finite and positive almost surely, so its tail can be made arbitrarily
small without a moment estimate. The horizon and then the pool threshold may
depend on both the tolerance and the error budget on that row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location Slice

variable {E Λ : Type*} {Ω : ℕ → Type*} [MeasurableSpace E] [MeasurableSpace Λ]
    [∀ m, MeasurableSpace (Ω m)]
    {π : Measure E} [IsProbabilityMeasure π] {ν : Measure Λ} [IsProbabilityMeasure ν]
    {μ : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (μ m)]
    {z L : E → ℝ} {J : ℝ → E → Λ → E} {F G : ∀ m, ℝ → E → Ω m → E}

def failedHit {A : Type*} (z L : E → ℝ) (δ : ℝ) (D K : ℝ → E → A → E) (n : ℕ) :
    Set (DirectNoise E A n) :=
  {ζ | ¬ ∃ k, 1 ≤ k ∧ History.gap z L δ n k (directHistory z D n ζ) < 0 ∧
    Through (directHistory z D n ζ) (directHistory z K n ζ) k}

section Comparison
variable (hz : Measurable z) (hL : Measurable L)
    (hits : ∀ n, ∀ᵐ ζ ∂directLaw π ν n, ∀ δ : ℝ, 0 < δ → directIndex z J L δ n ζ ≠ 0)
    (law : ∀ n m, IdentDistrib (directHistory z J n) (directHistory z (F m) n)
      (directLaw π ν n) (directLaw π (μ m) n))
    (hprefix : ∀ n l, Tendsto (fun m => (directLaw π (μ m) n).real
      {ζ | ¬ Through (directHistory z (F m) n ζ) (directHistory z (G m) n ζ) l}) atTop (𝓝 0))

include hz hL hits law hprefix

theorem uncapped_limit (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m => (directLaw π (μ m) n).real (failedHit z L δ (F m) (G m) n))
      atTop (𝓝 0) := by
  classical
  let A := fun l => {k : ℕ | k = 0 ∨ l < k}
  let B := fun l => directIndex z J L δ n ⁻¹' A l
  have hi (m : ℕ) : IdentDistrib (directIndex z J L δ n) (directIndex z (F m) L δ n)
      (directLaw π ν n) (directLaw π (μ m) n) :=
    (law n m).comp (History.measurable_index hz hL δ n)
  have hanti : Antitone B := by
    intro i j hij ζ hζ
    exact Or.imp_right (fun h => lt_of_le_of_lt hij h) hζ
  have hzero : directLaw π ν n (⋂ l, B l) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hits n] with ζ hζ
    intro h
    have hh : directIndex z J L δ n ζ = 0 ∨
        directIndex z J L δ n ζ < directIndex z J L δ n ζ :=
      Set.mem_iInter.mp h (directIndex z J L δ n ζ)
    exact hh.elim (hζ δ hδ) (lt_irrefl _)
  have ht := tendsto_measure_iInter_atTop (μ := directLaw π ν n) (s := B)
    (fun l => (hi 0).aemeasurable_fst.nullMeasurable
      ((Set.to_countable (A l)).measurableSet)) hanti ⟨0,measure_ne_top _ _⟩
  rw [hzero] at ht
  have tail : Tendsto (fun l => (directLaw π ν n).real (B l)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero,measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le measureReal_nonneg, fun ε hε => ?_⟩
  obtain ⟨l,hl⟩ := (tail.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [(hprefix n l).eventually (gt_mem_nhds (half_pos hε))] with m hm
  have he : (directLaw π (μ m) n).real (directIndex z (F m) L δ n ⁻¹' A l) =
      (directLaw π ν n).real (B l) :=
    congrArg ENNReal.toReal ((hi m).measure_mem_eq (Set.to_countable (A l)).measurableSet).symm
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans (measureReal_union_le _ _))
    ((add_lt_add (he.trans_lt hl) hm).trans_eq (add_halves ε))
  intro ζ hζ
  by_cases ha : directIndex z (F m) L δ n ζ ∈ A l
  · exact Or.inl ha
  refine Or.inr fun h => hζ ?_
  change ¬ (directIndex z (F m) L δ n ζ = 0 ∨ l < directIndex z (F m) L δ n ζ) at ha
  obtain ⟨hn,hk⟩ := not_or.mp ha
  refine ⟨directIndex z (F m) L δ n ζ,Nat.one_le_iff_ne_zero.mpr hn,?_,
    Through.mono h (le_of_not_gt hk)⟩
  simp only [Pool.directIndex, Function.comp_apply, History.index] at hn ⊢
  split
  next he => exact (Nat.find_spec he).2
  next he => simp [he] at hn

theorem uncapped_threshold {δ ε : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hε : ∀ n, 0 < ε n) :
    ∃ M : ℕ → ℕ, ∀ n m, M n ≤ m →
      (directLaw π (μ m) n).real (failedHit z L (δ n) (F m) (G m) n) ≤ ε n := by
  have h := fun n => eventually_atTop.1
    ((uncapped_limit hz hL hits law hprefix n (hδ n)).eventually (gt_mem_nhds (hε n)))
  choose M hM using h
  exact ⟨M,fun n m hm => (hM n m hm).le⟩

theorem uncapped_agreement {δ : ℝ} {ε : ℕ → ℝ} (hδ : 0 < δ) (hε : ∀ n, 0 < ε n)
    (hrate : Tendsto (fun n => population n * ε n) atTop (𝓝 0)) :
    ∃ M : ℕ → ℕ, ∀ m : ℕ → ℕ, (∀ n, M n ≤ m n) →
      Agreement π (fun n => μ (m n)) z (fun n => F (m n)) (fun n => G (m n)) L δ := by
  obtain ⟨M,hM⟩ := uncapped_threshold hz hL hits law hprefix (δ := fun _ => δ) (fun _ => hδ) hε
  refine ⟨M,fun m hm => ⟨fun n => failedHit z L δ (F (m n)) (G (m n)) n,?_,
    fun _ _ h => not_not.mp h⟩⟩
  exact squeeze_zero (fun _ => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    (fun n => mul_le_mul_of_nonneg_left (hM n _ (hm n)) (by unfold population; positivity)) hrate

/-- The same exceptional set and threshold work for every larger tolerance,
even one chosen after seeing the row. -/
theorem uncapped_simultaneous {δ ε : ℕ → ℝ} (h0 : ∀ x, 0 ≤ L x)
    (hδ : ∀ n, 0 < δ n) (hε : ∀ n, 0 < ε n) :
    ∃ M : ℕ → ℕ, ∀ n m, M n ≤ m →
      (directLaw π (μ m) n).real
        {ζ | ∃ b ≥ δ n, ζ ∈ failedHit z L b (F m) (G m) n} ≤ ε n := by
  obtain ⟨M,hM⟩ := uncapped_threshold hz hL hits law hprefix hδ hε
  refine ⟨M,fun n m hm => (measureReal_mono ?_).trans (hM n m hm)⟩
  rintro ζ ⟨b,hb,hζ⟩ ⟨k,hk,hg,hp⟩
  refine hζ ⟨k,hk,lt_of_le_of_lt ?_ hg,hp⟩
  unfold History.gap
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg fun i _ =>
    mul_nonneg (eventWeight_succ_pos n i).le (h0 _))) _

end Comparison

/-- A readout may include the index, any number of totals and the stopped
labelled path itself. The bound holds for outer probabilities. -/
theorem uncapped_readout {A B : Type*} [MeasurableSpace A]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (D K : ℝ → E → A → E)
    (n : ℕ) (δ : ℝ) (R : ℕ → History E n → B)
    (hR : ∀ i (P Q : History E n), Through P Q i → R i P = R i Q) (S : Set B) :
    |(directLaw π ρ n).real
        {ζ | R (directIndex z D L δ n ζ) (directHistory z D n ζ) ∈ S} -
      (directLaw π ρ n).real
        {ζ | R (directIndex z K L δ n ζ) (directHistory z K n ζ) ∈ S}| ≤
      (directLaw π ρ n).real (failedHit z L δ D K n) := by
  let T := fun (J : ℝ → E → A → E) ζ => R (directIndex z J L δ n ζ) (directHistory z J n ζ)
  have he (ζ) (h : ζ ∉ failedHit z L δ D K n) : T D ζ = T K ζ := by
    obtain ⟨k,hk,hg,hp⟩ := not_not.mp h
    obtain ⟨hi,hb⟩ := Through.index hp hk hg
    unfold T Pool.directIndex
    simp only [Function.comp_apply]
    rw [← hi]
    exact hR _ _ _ (hp.mono hb)
  have bound (X Y : DirectNoise E A n → B) (h : ∀ ζ, ζ ∉ failedHit z L δ D K n → X ζ = Y ζ) :
      (directLaw π ρ n).real (X ⁻¹' S) - (directLaw π ρ n).real (Y ⁻¹' S) ≤
        (directLaw π ρ n).real (failedHit z L δ D K n) := by
    rw [sub_le_iff_le_add']
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ζ hζ
    by_cases hf : ζ ∈ failedHit z L δ D K n
    · exact Or.inr hf
    exact Or.inl (show Y ζ ∈ S by rw [← h ζ hf]; exact hζ)
  exact abs_sub_le_iff.mpr ⟨bound _ _ he,bound (T K) (T D) (fun ζ h => (he ζ h).symm)⟩

end ParticleReview.Growing
