module

public import ParticleGrowingTransferLaw

/-! # Transfer of stopped inference through a common strict hit

Only the probability of the exceptional histories enters the bounds.
The exceptional sets need not be measurable. Vanishing probability suffices
for the weak laws. A bound of order
o(1/N) suffices for scaled moments. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location Slice

variable {E : Type*} {Ω : ℕ → Type*} [MeasurableSpace E] [∀ n, MeasurableSpace (Ω n)]
    {π : Measure E} [IsProbabilityMeasure π] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {z L u : E → ℝ} {F G : ∀ n, ℝ → E → Ω n → E} {δ t α β V W : ℝ}

def Agree (moments : Bool) (π : Measure E) [IsProbabilityMeasure π] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (z : E → ℝ) (F G : ∀ n, ℝ → E → Ω n → E) (L : E → ℝ) (δ : ℝ) : Prop :=
  ∃ M : ∀ n, Set (DirectNoise E (Ω n) n),
    Tendsto (fun n => if moments then population n * (directLaw π (μ n) n).real (M n)
      else (directLaw π (μ n) n).real (M n)) atTop (𝓝 0) ∧
    ∀ n ζ, ζ ∉ M n → ∃ k, 1 ≤ k ∧ History.gap z L δ n k (directHistory z (F n) n ζ) < 0 ∧
      Through (directHistory z (F n) n ζ) (directHistory z (G n) n ζ) k

abbrev Agreement := Agree (E := E) (Ω := Ω) true
abbrev WeakAgreement := Agree (E := E) (Ω := Ω) false

theorem Agreement.weak (h : Agreement π μ z F G L δ) :
    WeakAgreement π μ z F G L δ := by
  obtain ⟨M,hr,he⟩ := h
  refine ⟨M,?_,he⟩
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n =>
    le_mul_of_one_le_left measureReal_nonneg ?_) hr
  unfold population
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem WeakAgreement.stop (h : WeakAgreement π μ z F G L δ) (hz : Measurable z) (hL : Measurable L)
    (hG : ∀ n, Measurable (fun t : ℝ × E × Ω n => G n t.1 t.2.1 t.2.2))
    (hs : RowStop π μ z F L δ t) : RowStop π μ z G L δ t := by
  obtain ⟨M,hr,he⟩ := h
  have hm : Tendsto (fun n => (directLaw π (μ n) n).real (M n)) atTop (𝓝 0) := hr
  have hm' : Tendsto (fun n => directLaw π (μ n) n (M n)) atTop (𝓝 0) := by
    simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal hm
  have tr (A : ℕ → ℕ → Prop)
      (ha : Tendsto (fun n => directLaw π (μ n) n
        {ζ | A n (directIndex z (F n) L δ n ζ)}) atTop (𝓝 0)) :
      Tendsto (fun n => directLaw π (μ n) n {ζ | A n (directIndex z (G n) L δ n ζ)}) atTop (𝓝 0) := by
    have hb := ha.add hm'
    rw [zero_add] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => bot_le) fun n => (measure_mono ?_).trans (measure_union_le _ _)
    intro ζ hζ
    by_cases hmζ : ζ ∈ M n
    · exact Or.inr hmζ
    obtain ⟨k,hk,hg,hp⟩ := he n ζ hmζ
    have hi : directIndex z (F n) L δ n ζ = directIndex z (G n) L δ n ζ := (hp.index hk hg).1
    exact Or.inl (show A n (directIndex z (F n) L δ n ζ) by rw [hi]; exact hζ)
  exact ⟨hs.positive, hs.crossing, hs.before, hs.after,
    fun n => (History.measurable_index hz hL δ n).comp (measurable_directHistory hz (hG n) n),
    tr (fun _ k => k = 0) hs.miss, fun ε hε =>
      tr (fun n k => ε ≤ |(k : ℝ) / population n - t|) (hs.consistent ε hε)⟩

theorem Agree.transfer {moments : Bool} (h : Agree moments π μ z F G L δ) (hz : Measurable z) (hL : Measurable L)
    (hG : ∀ n, Measurable (fun t : ℝ × E × Ω n => G n t.1 t.2.1 t.2.2))
    (hu : Measurable u) (bounded : moments = true → (∀ x, 0 ≤ L x) ∧ ∃ U : ℝ, ∀ x, |u x| ≤ U)
    (hr : Reports moments π μ z F L u δ t α β V W) : Reports moments π μ z G L u δ t α β V W := by
  obtain ⟨M,hrate,he⟩ := h
  have tr {c v : ℝ} (R : ∀ n, History E n → ℝ) (hm : ∀ n, Measurable (R n))
      (hbound : moments = true → ∃ U, ∀ n P, |R n P| ≤ U)
      (heq : ∀ n (P Q : History E n) k, 1 ≤ k → History.gap z L δ n k P < 0 →
        Through P Q k → R n P = R n Q)
      (href : Report moments (fun n => directLaw π (μ n) n) (fun n ζ => R n (directHistory z (F n) n ζ)) c v) :
      Report moments (fun n => directLaw π (μ n) n) (fun n ζ => R n (directHistory z (G n) n ζ)) c v := by
    have hmeas := fun n => (hm n).comp (measurable_directHistory hz (hG n) n)
    have sub (n : ℕ) : {ζ | R n (directHistory z (F n) n ζ) ≠
        R n (directHistory z (G n) n ζ)} ⊆ M n := by
      intro ζ hζ
      by_contra hn
      obtain ⟨k,hk,hg,hp⟩ := he n ζ hn
      exact hζ (heq n _ _ k hk hg hp)
    cases moments
    · refine ⟨hmeas, tendstoInDistribution_of_agreement href.2
        (fun n => ((hmeas n).sub_const c).const_mul _)
        (fun n => (measurableSet_eq_fun (href.1 n) (hmeas n)).compl)
        (squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono (sub n)) hrate)
        (fun n => ae_of_all _ fun ζ hζ => ?_)⟩
      have eq : R n (directHistory z (F n) n ζ) = R n (directHistory z (G n) n ζ) :=
        not_not.mp hζ
      exact congrArg (fun x => Real.sqrt (population n) * (x - c)) eq.symm
    · obtain ⟨U,hb⟩ := hbound rfl
      refine Mix.Report.transfer href hmeas
        (fun n => ae_of_all _ fun _ => hb n _) (fun n => ae_of_all _ fun _ => hb n _) ?_
      exact squeeze_zero (fun n => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
        (fun n => mul_le_mul_of_nonneg_left (measureReal_mono (sub n))
          (by unfold population; positivity)) hrate
  let T := fun (D : ∀ n, ℝ → E → Ω n → E) (J : ∀ n, History E n → ℕ) =>
    Report moments (fun n => directLaw π (μ n) n) (fun n ζ => History.total z u n
      (J n (directHistory z (D n) n ζ)) (directHistory z (D n) n ζ)) α V ∧
    Report moments (fun n => directLaw π (μ n) n) (fun n ζ => History.posterior z L u n
      (J n (directHistory z (D n) n ζ)) (directHistory z (D n) n ζ)) β W
  have both (J : ∀ n, History E n → ℕ) (hm : ∀ n, Measurable (J n))
      (hj : ∀ n (P Q : History E n) k, 1 ≤ k → History.gap z L δ n k P < 0 →
        Through P Q k → J n P = J n Q ∧ J n P ≤ k) (ref : T F J) : T G J := by
    constructor
    · refine tr (fun n P => History.total z u n (J n P) P)
        (fun n => History.measurable_total_index hz hu (hm n))
        (fun h => by
          obtain ⟨_,U,hb⟩ := bounded h
          exact ⟨U,fun _ P => total_bound hb z P _⟩) ?_ ref.1
      intro n P Q k hk hg hp
      obtain ⟨h1,h2⟩ := hj n P Q k hk hg hp
      rw [← h1]
      exact (hp.mono h2).total z u
    · refine tr (fun n P => History.posterior z L u n (J n P) P)
        (fun n => History.measurable_posterior_index hz hL hu (hm n))
        (fun h => by
          obtain ⟨h0,U,hb⟩ := bounded h
          exact ⟨U,fun _ P => posterior_bound h0 hb z P _⟩) ?_ ref.2
      intro n P Q k hk hg hp
      obtain ⟨h1,h2⟩ := hj n P Q k hk hg hp
      rw [← h1]
      exact (hp.mono h2).posterior z L u
  exact ⟨both _ (History.measurable_index hz hL δ) (fun _ _ _ _ hk hg hp => hp.index hk hg) hr.1,
    fun b hb => both _ (fun n => History.measurable_deadline hz hL δ (b n) n)
      (fun n _ _ _ hk hg hp => hp.deadline hk hg (b n)) (hr.2 b hb)⟩

theorem Agreement.stop (h : Agreement π μ z F G L δ) (hz : Measurable z) (hL : Measurable L)
    (hG : ∀ n, Measurable (fun t : ℝ × E × Ω n => G n t.1 t.2.1 t.2.2))
    (hs : RowStop π μ z F L δ t) : RowStop π μ z G L δ t :=
  h.weak.stop hz hL hG hs

theorem Agreement.reports (h : Agreement π μ z F G L δ) (hz : Measurable z) (hL : Measurable L)
    (hG : ∀ n, Measurable (fun t : ℝ × E × Ω n => G n t.1 t.2.1 t.2.2))
    (h0 : ∀ x, 0 ≤ L x) (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U)
    (hr : RowReports π μ z F L u δ t α β V W) : RowReports π μ z G L u δ t α β V W :=
  Agree.transfer h hz hL hG hu (fun _ => ⟨h0,bu⟩) hr

theorem WeakAgreement.reports (h : WeakAgreement π μ z F G L δ)
    (hz : Measurable z) (hL : Measurable L)
    (hG : ∀ n, Measurable (fun t : ℝ × E × Ω n => G n t.1 t.2.1 t.2.2))
    (hu : Measurable u) (hr : WeakReports π μ z F L u δ t α β V W) :
    WeakReports π μ z G L u δ t α β V W :=
  Agree.transfer h hz hL hG hu (by simp) hr

omit [IsProbabilityMeasure π] [∀ n, IsProbabilityMeasure (μ n)] in
theorem SameLaw.of_map_eq {Λ : ℕ → Type*} [∀ n, MeasurableSpace (Λ n)]
    {ν : ∀ n, Measure (Λ n)} {D : ∀ n, ℝ → E → Λ n → E}
    (hz : Measurable z)
    (hF : ∀ n, Measurable (fun t : ℝ × E × Ω n => F n t.1 t.2.1 t.2.2))
    (hD : ∀ n, Measurable (fun t : ℝ × E × Λ n => D n t.1 t.2.1 t.2.2))
    (he : ∀ n, (directLaw π (μ n) n).map (directHistory z (F n) n) =
      (directLaw π (ν n) n).map (directHistory z (D n) n)) :
    SameLaw π μ ν z F D :=
  fun n => ⟨(measurable_directHistory hz (hF n) n).aemeasurable,
    (measurable_directHistory hz (hD n) n).aemeasurable, he n⟩

section Fixed
variable {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ}
    [IsProbabilityMeasure ν] {D : ℝ → E → Λ → E}

theorem ofDirectReports (h : DirectReports π ν z D L u δ t α β V W) :
    RowReports π (fun _ => ν) z (fun _ => D) L u δ t α β V W := h

theorem RowReports.direct (h : RowReports π (fun _ => ν) z (fun _ => D) L u δ t α β V W) :
    DirectReports π ν z D L u δ t α β V W := h
end Fixed

end ParticleReview.Growing
