module

public import ParticleTimeTravelTally

/-! # The count drift on the Gaussian row

The condition S can be checked after deletion. If it fails the
count is interrupted even before a parent is chosen.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n : ℕ}

theorem time_travel_lift {j l : ℕ} (h : j ≤ l)
    {B : Noise M.toSamplerData n → Set (Point d)}
    (hB : MeasurableSet[(completedFiltration M.toSamplerData n j).prod inferInstance]
      {p : Noise M.toSamplerData n × Point d | p.2 ∈ B p.1}) :
    MeasurableSet[(completedFiltration M.toSamplerData n l).prod inferInstance]
      {p : Noise M.toSamplerData n × Point d | p.2 ∈ B p.1} :=
  hB.preimage ((measurable_fst.mono le_rfl ((completedFiltration M.toSamplerData n).mono h)).prodMk
    measurable_snd)

theorem time_travel_row {j m : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (B : Noise M.toSamplerData n → Set (Point d))
    (hB : MeasurableSet[(completedFiltration M.toSamplerData n j).prod inferInstance]
      {p : Noise M.toSamplerData n × Point d | p.2 ∈ B p.1})
    (hu : ∀ ω, ∀ x ∈ B ω, ∀ y, M.likelihood x ≤ M.likelihood y → y ∈ B ω)
    (A S : ℕ → Set (Noise M.toSamplerData n))
    (ha : ∀ t ≤ m, MeasurableSet[completedFiltration M.toSamplerData n (j+t)] (A t))
    (hlt : ∀ t ≤ m, ∀ ω ∈ A t, timeTravelTally M B (j+t) ω < n+2)
    (hn : ∀ t < m, A (t+1) ⊆ A t)
    (hs : ∀ t < m, MeasurableSet[deletionSigma M.toSamplerData n (j+t)] (S t))
    (hi : ∀ t < m, A (t+1) ⊆ S t)
    (hb : ∀ t < m, ∀ᵐ ω ∂runLaw M.toSamplerData n, ω ∈ A t → ω ∈ S t →
      let X := live M.toSamplerData n ω (j+t)
      let v := victim M.toSamplerData X (ω.2 (j+t)).1
      let f := (B ω).indicator (fun _ => (1:ℝ))
      (∀ i, X i ∈ B ω → r ≤ replacementTest M (M.mass (X v)) f (X i)) ∧
      (∃ i, i ≠ v ∧ r ≤ replacementTest M (M.mass (X v)) f (X i))) :
    TravelCount (runLaw M.toSamplerData n)
      (fun t => completedFiltration M.toSamplerData n (j+t))
      (fun t => timeTravelTally M B (j+t)) A (n+2) m r := by
  let D := M.toSamplerData
  let P := runLaw D n
  refine ⟨by omega,hr,fun _ _ => (completedFiltration D n).le _,fun t _ =>
    measurable_timeTravelTally M B (time_travel_lift M (Nat.le_add_right j t) hB),
    ha,hlt,hn,?_,?_⟩
  · intro t ht ω hw
    exact (Nat.le_add_right _ _).trans_eq
      (timeTravelTally_step M B (hu ω) (hlt t ht.le ω (hn t ht hw))).2.symm
  intro t ht k hk U hU h
  let a := r * max 1 (k:ℝ) / ((n+2:ℕ):ℝ)
  have ha1 : a ≤ 1 := by
    have hm : max 1 (k:ℝ) ≤ ((n+2:ℕ):ℝ) :=
      max_le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) (by exact_mod_cast hk.le)
    exact (div_le_one (by positivity : (0:ℝ) < (n+2:ℕ))).mpr
      ((mul_le_of_le_one_left (by positivity) hr').trans hm)
  have hD := (deletionSigma_le_completed_succ D n (j+t)).trans ((completedFiltration D n).le _)
  have hU' := completed_le_deletionSigma D n (j+t) _ hU
  have hh := time_travel_birth M (c := a) (j+t) B
    (time_travel_lift M (Nat.le_add_right j t) hB) (hU'.inter (hs t ht)) (by
      filter_upwards [hb t ht] with ω hwk
      rintro ⟨hw,hs'⟩
      obtain ⟨hw',he⟩ := h ω hw
      obtain ⟨hp,i,hiv,hib⟩ := hwk hw' hs'
      have hsum := timeTravelTally_sum M B (hu ω) (hlt t ht.le ω hw') hp
      rw [he] at hsum
      have hh' : r ≤ timeBirthSum M (j+t) ω (B ω) :=
        hib.trans (time_travel_sum_single M ω i hiv)
      refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ r*max 1 (k:ℝ))
        (by positivity : 0 < (n+1:ℝ)) (show (n+1:ℝ) ≤ (n+2:ℕ) by push_cast; linarith)).trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_max_of_nonneg _ _ hr,mul_one]
      exact max_le hh' hsum)
  let W := (U ∩ S t) ∩ {ω | birth D n ω (j+t+1) ∈ B ω}
  have hd : Disjoint W (U \ S t) := disjoint_left.mpr fun _ hw hw' => hw'.2 hw.1.2
  have hd' : Disjoint (U ∩ S t) (U \ S t) := disjoint_left.mpr fun _ hw hw' => hw'.2 hw.2
  have hm := hD _ (hU'.diff (hs t ht))
  have he : P.real U = P.real (U ∩ S t) + P.real (U \ S t) := by
    rw [← measureReal_union hd' hm,inter_union_sdiff]
  change a * P.real U ≤ _
  rw [he,mul_add]
  refine (add_le_add hh (mul_le_of_le_one_left measureReal_nonneg ha1)).trans ?_
  rw [← measureReal_union hd hm]
  refine measureReal_mono ?_
  rintro ω (⟨⟨hw,_⟩,hy⟩|⟨hw,hy⟩)
  · refine ⟨hw,Or.inr ?_⟩
    have he' := (timeTravelTally_step M B (hu ω) (hlt t ht.le ω (h ω hw).1)).2
    change birth M.toSamplerData n ω (j+t+1) ∈ B ω at hy
    rw [indicator_of_mem hy,(h ω hw).2] at he'
    exact (Nat.lt_succ_self k).trans_eq he'.symm
  · exact ⟨hw,Or.inl fun h' => hy (hi t ht h')⟩

end ParticleReview.Shrinking
