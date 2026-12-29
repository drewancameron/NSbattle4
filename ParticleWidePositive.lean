module

public import ParticleWideDrift
public import ParticleWideInitial
public import ParticleWideStripLower

/-! # Positive expected drift from asymmetric strips

Apply the same comparison to the unit mark and the selected rank
indicator. The unit drift is identically zero. Its strip therefore
recovers the negative of the empirical fluctuation, up to the two
controlled errors. At a fixed small time h the initial deficit is
of order √h, whereas all earlier drifts cost at most order h. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling EvidenceBounds
open scoped Topology
namespace ParticleReview.Growing.Wide
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem point_lower {D X Y A B U V W : ℝ} (h₁ : |0 - (Y+A)| ≤ U)
    (h₂ : |D - (X+B)| ≤ V) (h₃ : max A 0 - W ≤ B) :
    X + max (-Y) 0 - U - V - W ≤ D := by
  have hu := (abs_nonneg _).trans h₁
  have h : max (-Y) 0 ≤ max A 0 + U :=
    max_le (by linarith only [(abs_le.mp h₁).2,le_max_left A 0])
      (add_nonneg (le_max_right ..) hu)
  linarith only [h,(abs_le.mp h₂).1,h₃]

private theorem integral_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D X Y U V W : Ω → ℝ} {p : ℝ} (idrift : Integrable D P) (ix : Integrable X P)
    (iy : Integrable Y P) (iu : Integrable U P) (iv : Integrable V P) (iw : Integrable W P)
    (h : ∀ ω, X ω + max (-Y ω) 0 - U ω - V ω - W ω ≤ (1-p)*D ω) :
    (∫ ω, X ω ∂P) + (∫ ω, max (-Y ω) 0 ∂P) - (∫ ω, U ω ∂P) -
      (∫ ω, V ω ∂P) - (∫ ω, W ω ∂P) ≤ (1-p)*(∫ ω, D ω ∂P) := by
  have im : Integrable (fun ω => max (-Y ω) 0) P := iy.neg.sup (integrable_const _)
  erw [← integral_const_mul, ← integral_add ix im, ← integral_sub (ix.add im) iu,
    ← integral_sub ((ix.add im).sub iu) iv, ← integral_sub (((ix.add im).sub iu).sub iv) iw]
  exact integral_mono ((((ix.add im).sub iu).sub iv).sub iw) (idrift.const_mul _) h

private theorem choose_time {c L H : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hH : 0 < H) :
    ∃ h ∈ Ioc (0:ℝ) 1, h ≤ H ∧ L * h < c * Real.sqrt h := by
  let a := min (min 1 (Real.sqrt H)) (c / (L+1))
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have h₂ : a ≤ Real.sqrt H := (min_le_left ..).trans (min_le_right ..)
  have h₃ : a * (L+1) ≤ c := (le_div_iff₀ (by positivity : 0 < L+1)).mp (min_le_right ..)
  refine ⟨a^2,⟨by positivity, by nlinarith⟩, (pow_le_pow_left₀ ha.le h₂ 2).trans_eq
    (Real.sq_sqrt hH.le),?_⟩
  rw [Real.sqrt_sq ha.le, sq, ← mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith) ha

/-- The time and the lower bound are uniform in the allowed prior
mass. The mark and the selected subsequence may depend on that mass. -/
theorem positive_drift (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible)
    (hw : ¬ RootBound K) {H : ℝ} (hH : 0 < H) :
    ∃ h ∈ Ioc (0:ℝ) 1, h ≤ H ∧ ∃ b : ℝ, 0 < b ∧ ∀ δ : ℝ, 0 < δ →
      ∃ f : Point d → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
        (∫ x, f x ∂M.prior) ≤ δ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᶠ i in atTop, ∀ j, completed (K (φ i)) (h/2) ≤ j → j < completed (K (φ i)) h →
          b ≤ ∫ ω, predictiveDrift S (K (φ i)) ω j f ∂runLaw M (K (φ i)) := by
  obtain ⟨c,hc,hinit⟩ := initial_negative_lower S
  obtain ⟨C,hC,hgap⟩ := drift_gap S K hp hrev
  obtain ⟨L,hL,hmean⟩ := mean_bounds S K hp hrev
  obtain ⟨_,_,hd⟩ := drift_moment S K hp hrev zero_le_one
  obtain ⟨h,hh,hH',hsmall⟩ := choose_time hc (show 0 ≤ 2*(L+C) by positivity) hH
  let b := (c * Real.sqrt h - 2*(L+C)*h)/4
  have hb : 0 < b := by unfold b; linarith only [hsmall]
  refine ⟨h,hh,hH',b,hb,?_⟩
  intro δ hδ
  obtain ⟨f,hf,hn,bf,hvol,φ,hφ,hstrip⟩ := strip_lower S K hp hrev hw hh.1.le hδ
  have hbf x : |f x| ≤ 1 := (abs_of_nonneg (hn x)).trans_le (bf x)
  let e : Point d → ℝ := fun _ => 1
  have be (x) : |e x| ≤ 1 := by simp [e]
  refine ⟨f,hf,hn,bf,hvol,φ,hφ,?_⟩
  filter_upwards [hstrip b hb,hφ.tendsto_atTop.eventually (hinit h hh),
    hφ.tendsto_atTop.eventually (hgap measurable_const be hb),
    hφ.tendsto_atTop.eventually (hgap hf hbf hb)] with i hi hi₀ hi₁ hi₂ j hj hj'
  let k := K (φ i)
  let P := runLaw M k
  have ht : time k (j+1) ∈ Icc (h/2) h := ⟨(lt_time_completed_succ k (h/2)).le.trans
    (time_mono k (Nat.succ_le_succ hj)),time_succ_le_of_lt_completed k hj'⟩
  have hjh : time k j ≤ h := (time_mono k (Nat.le_succ j)).trans ht.2
  have hj1 := hjh.trans hh.2
  obtain ⟨W,iw,lw,hw'⟩ := hi j hj'
  obtain ⟨U,iu,lu,hu⟩ := hi₁ j hj1
  obtain ⟨V,iv,lv,hv⟩ := hi₂ j hj1
  let X (ω) := centeredRecord S k ω j (endpoint S k j f)
  let Y (ω) := centeredRecord S k ω j (endpoint S k j e)
  let D (ω) := predictiveDrift S k ω j f
  obtain ⟨mx,bx⟩ := endpoint_properties S k j hf hbf
  obtain ⟨my,by'⟩ := endpoint_properties S k j measurable_const be
  have ix : Integrable X P := integrable_centered S k j ⟨mx,1,bx⟩
  have iy : Integrable Y P := integrable_centered S k j ⟨my,1,by'⟩
  have idrift : Integrable D P := (hd (φ i) j hj1 hf hbf).1.integrable (by norm_num)
  have hl := integral_lower (p := fraction k) idrift ix iy iu iv iw (fun ω => by
    have hu' := hu ω
    erw [drift_one S, mul_zero] at hu'
    exact point_lower hu' (hv ω) (hw' ω))
  have hx : -(L * time k j) ≤ ∫ ω, X ω ∂P := (abs_le.mp (hmean (φ i) j hj1 mx bx).1).1
  have hy : c * Real.sqrt h - L * time k j ≤ ∫ ω, max (-Y ω) 0 ∂P := by
    apply le_trans _ (hmean (φ i) j hj1 my by').2
    apply sub_le_sub_right
    erw [endpoint_one S]
    exact hi₀ k _ ht
  have h₁ : b ≤ (1-fraction k) * ∫ ω, D ω ∂P := by
    have ht' := mul_le_mul_of_nonneg_left hjh (show 0 ≤ 2*(L+C) by positivity)
    unfold b at lu lv lw ⊢
    linarith only [hl,lu,lv,lw,hx,hy,ht']
  by_contra! hlt
  exact (not_lt.mpr h₁) ((mul_lt_mul_of_pos_left hlt (sub_pos.mpr (fraction_lt_one k))).trans_le
    (mul_le_of_le_one_left hb.le (sub_le_self _ (fraction_pos k).le)))

end ParticleReview.Growing.Wide
