module

public import ParticleOccupancyGrowth
public import ParticleOccupancyAccumClear

/-! # Strict clearance and a simultaneous miss of the moving set

Choose the required count before choosing the scaled cut. The cost
of incomplete clearance is relative to the probability of reaching
that count, so even a very unlikely prefix can give a positive bound.
The two factors for avoidance cover the prefix and the remaining births. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

private theorem choose_count {W p θ : ℝ} (hp : 0 < p) (ht : θ < 1) :
    ∃ m : ℕ, 2 ≤ m ∧ W / ((m:ℝ)-1) ≤ (1-θ)*p := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 2 (1 + W / ((1-θ)*p)))
  have h2 := (le_max_left ..).trans hm.le
  have h2' : (2:ℝ) ≤ m := h2
  refine ⟨m,by exact_mod_cast h2',?_⟩
  rw [div_le_iff₀' (by linarith only [h2'])]
  apply (div_le_iff₀ (mul_pos (sub_pos.mpr ht) hp)).mp
  linarith only [(le_max_right ..).trans hm.le]

private theorem fill_algebra {p θ v w y e ε : ℝ}
    (hp : p ≤ 1) (hp0 : 0 < p) (ht : θ ∈ Ioo (0:ℝ) 1)
    (hw : w ≤ (1-θ)*p) (he : 0 ≤ e) (hε : 0 ≤ ε)
    (h₁ : v ≤ e + ε/3) (h₂ : p*e ≤ y + (w*e + ε/3) + ε/3) :
    θ*p*v ≤ y + ε := by
  have ht' : θ*p ≤ 1 := (mul_le_of_le_one_left hp0.le ht.2.le).trans hp
  linarith only [h₂,mul_le_mul_of_nonneg_right hw he,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg ht.1.le hp0.le),
    mul_le_of_le_one_left hε ht']

/-- Strict clearance at a/(NR) together with absence of D at the stop.
The same m works for every fixed cut a and every positive lower bound
z on the scaled mass outside D. The eventual row can depend on a and z. -/
theorem occupancy_fill (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (D₀ : ℝ) (hd₀ : ∀ᶠ n in atTop, population n * δ n ≤ D₀) :
    ∃ H c : ℝ, 0 < H ∧ 0 < c ∧ ∀ {b θ : ℝ}, 0 ≤ b → θ ∈ Ioo (0:ℝ) 1 →
      ∃ m : ℕ, 0 < m ∧ ∀ {a z ε : ℝ}, 0 < a → 0 < z → 0 < ε →
      ∀ {D : ℕ → Set (Point d)}, (∀ n, MeasurableSet (D n)) → ∀ᶠ n in atTop,
        z ≤ population n * occupancyScale n (δ n) * M.prior.real (occupancyOutside M δ D a n) →
        population n * M.prior.real (occupancyInside M δ D a n) * log (1 / δ n) ≤ b →
        θ * exp (-(H*b)) * occupancyGain c z m ≤
          (runLaw M.toSamplerData n).real {ω |
            currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) <
              a / (population n * occupancyScale n (δ n)) ∧
            ∀ i, live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∉ D n} + ε := by
  obtain ⟨W,_,hclear⟩ := occupancy_clear M hδ D₀ hd₀
  obtain ⟨C,hC,hcont⟩ := occupancy_continue M
  obtain ⟨H,c,hH,hc,hgrowth⟩ := occupancy_growth M hδ hd
  refine ⟨4*C+H,c,by positivity,hc,?_⟩
  intro b θ hb ht
  let p := exp (-(4*C*b))
  have hp : 0 < p := exp_pos _
  have hp1 : p ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  obtain ⟨m,hm,hcost⟩ := choose_count (W := W) hp ht.2
  have hm0 : 0 < m := by omega
  refine ⟨m,hm0,?_⟩
  intro a z ε ha hz hε D hD
  have he : 0 < ε/3 := by positivity
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hsmall := (hN.const_div_atTop a).const_mul c
  rw [mul_zero] at hsmall
  filter_upwards [occupancy_volume M δ hD ha,occupancy_start_le hδ hd,
    hclear _ he,hgrowth hb hm0 hz he,occupancy_survival_factor hδ hd hC b,
    (occupancy_late M hδ hd).eventually_le_const he,
    hsmall.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)]
      with n hv hju hclr hgr hf hlate hsmall' hvol hbud
  let A := occupancyInside M δ D a n
  let B := occupancyOutside M δ D a n
  let q := a / (population n * occupancyScale n (δ n))
  let μ := runLaw M.toSamplerData n
  let j := occupancyStart n (occupancyScale n (δ n))
  let u := completed n (2 * log (1 / δ n))
  let E := occupancyProgress M A q n m j
  have hA := measurable_occupancyInside M δ hD a n
  have hB := measurable_occupancyOutside M δ hD a n
  have ha' : ∀ x ∈ A, M.mass x < r 1 := fun _ h => lt_trans h.2 hv.1
  have hB' : c * M.prior.real B ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans hsmall'
    refine (measureReal_mono (occupancyOutside_subset_cut M δ D a n)).trans ?_
    rw [hv.2.1]
    exact div_le_div_of_nonneg_left ha.le (by unfold population; positivity)
      (population_le_occupancyNorm ..)
  have hi := hgr hA hB ha' (a := q) (fun _ h => h.1)
    (occupancyInside_disjoint_outside M δ D a n) hbud hvol hB'
  have hE : MeasurableSet[deletionSigma M.toSamplerData n j] E :=
    measurable_occupancyProgress hA q n m j
  have hbad := hclr (E := E) (a := q) (m := m) (by exact_mod_cast hm) hE (fun _ h => h.2.2)
  obtain ⟨hs,hpow⟩ := hf measureReal_nonneg hbud
  have hs0 : 0 ≤ 1 - C * M.prior.real A := le_trans (by norm_num) hs
  have hs1 : 1 - C * M.prior.real A ≤ 1 := sub_le_self _ (mul_nonneg hC.le measureReal_nonneg)
  have hsurv := hcont hju hA ha' hs0 hE (fun _ h => h.2.1)
  have hpe := (mul_le_mul_of_nonneg_right
    (hpow.trans (pow_le_pow_of_le_one hs0 hs1 (Nat.sub_le u j)))
    (show 0 ≤ μ.real E from measureReal_nonneg)).trans hsurv
  rw [show -((4*C+H)*b) = -(4*C*b) + -(H*b) by ring,exp_add,
    ← mul_assoc θ, mul_assoc (θ * _)]
  refine fill_algebra hp1 hp ht hcost measureReal_nonneg hε.le hi
    (hpe.trans ((measureReal_mono ?_).trans ((measureReal_union_le ..).trans
      (add_le_add ((measureReal_union_le ..).trans (add_le_add le_rfl hbad)) hlate))))
  rintro ω ⟨hω,havoid⟩
  rcases lt_or_ge u (stopIndex M.toSamplerData n ω (δ n)) with h|h
  · exact Or.inr h
  apply Or.inl
  rcases lt_or_ge (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))) q with hq|hq
  · exact Or.inl ⟨hq,fun i hi => havoid _ h i
      ⟨hi,(mass_live_le_currentMass M n ω _ i).trans_lt hq⟩⟩
  exact Or.inr ⟨hω,hq⟩

end ParticleReview.Shrinking
