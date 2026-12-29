module

public import ParticleModerateDriftOrbit
public import DriftCoordinateMoment

/-! # Record and predictive drift moments for orders up to four times the speed -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ} {h : ℕ → ℝ} {H : ℝ} {p : ℕ → ℕ}

/-- Scale a unit-envelope estimate to any deterministic envelope, including zero. -/
private theorem sup_moment_of_unit (M : Model d) (n : ℕ) {H B : ℝ} {p : ENNReal}
    (L : Noise M.toSamplerData n → ℝ → (Point d → ℝ) → ℝ)
    (hL : ∀ ω (t : ClockInterval H) (f : Point d → ℝ), Measurable f → (∀ x, |f x| ≤ 1) →
      ∀ c : ℝ, L ω t (fun x => c*f x) = c*L ω t f)
    (hu : ∀ f, Measurable f → (∀ x, |f x| ≤ 1) →
      let U := supError H (fun ω s => L ω s f)
      MemLp U p (runLaw M.toSamplerData n) ∧ lpNorm U p (runLaw M.toSamplerData n) ≤ B)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    let X := supError H (fun ω s => L ω s f)
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ B*C := by
  intro X
  let g := fun x => f x / C
  have hc := (abs_nonneg _).trans (hC 0)
  have bg (x) : |g x| ≤ 1 := by
    rcases hc.eq_or_lt with rfl | hc
    · simp [g]
    · simp [g,abs_div,abs_of_pos hc,(div_le_one hc).2 (hC x)]
  have he (x) : C*g x = f x := by
    rcases hc.eq_or_lt with rfl | hc
    · simpa using (abs_nonpos_iff.mp (hC x)).symm
    · dsimp [g]; field_simp
  let Y := supError H (fun ω s => L ω s g)
  have hXY : X = C • Y := by
    funext ω
    change (⨆ s : ClockInterval H, |L ω s f|) = C*(⨆ s : ClockInterval H, |L ω s g|)
    rw [Real.mul_iSup_of_nonneg hc]
    apply iSup_congr
    intro s
    have h := hL ω s g (hf.div_const C) bg C
    simp_rw [he] at h
    rw [h,abs_mul,abs_of_nonneg hc]
  obtain ⟨hm,hb⟩ := hu g (hf.div_const C) bg
  rw [hXY]
  refine ⟨hm.const_smul C,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hc,mul_comm _ C]
  exact mul_le_mul_of_nonneg_left hb hc

theorem record_moment (M : Model d) (hh : Scale h) (hH : 0 ≤ H)
    (hs : Orbital M h H) (hp : ∀ n, 0 < p n) (hp' : ∀ᶠ n in atTop, (p n : ℝ) ≤ 4 * h n ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (f : Point d → ℝ), Measurable f → ∀ C : ℝ, (∀ x, |f x| ≤ C) →
      let X := supError H (fun ω s => centeredRecord M n ω s f)
      MemLp X (p n) (runLaw M.toSamplerData n) ∧
        lpNorm X (p n) (runLaw M.toSamplerData n) ≤ B*h n*C := by
  obtain ⟨B,hB,hword⟩ := record_orbit M hh hH hs hp hp'
  refine ⟨B,hB,?_⟩
  filter_upwards [hword] with n hw
  intro f hf C hC
  apply sup_moment_of_unit M n (centeredRecord M n)
    (fun ω t _ hg bg => centeredRecord_mul M n ω t.2.1 hg bg) _ hf hC
  intro g hg bg U
  let F := fun _ : Fin 1 => g
  have hF (i) : Measurable (F i) := hg
  have hb (i x) : |F i x| ≤ 1 := bg x
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hdom (ω : Noise M.toSamplerData n) : ‖U ω‖ ≤
      ⨆ t : ClockInterval H, wordOrbitRecord M F 0 n ω t := by
    have hu : 0 ≤ U ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    rw [Real.norm_of_nonneg hu]
    apply ciSup_le
    intro t
    exact (le_wordOrbitRecord M hF hb ω t.2.1 (⟨0,[],le_rfl⟩ : WordOrbitIndex 1 0)).trans
      (le_ciSup (f := fun s : ClockInterval H => wordOrbitRecord M F 0 n ω s)
        ⟨_,forall_mem_range.mpr fun s => (wordOrbitRecord_bounds M hF hb 0 n ω s.2).2⟩ t)
  obtain ⟨hm,hn⟩ := hw F hF hb 0
  exact ⟨hm.mono' (measurable_centeredRecord_unit_sup M n hH hg bg).aestronglyMeasurable
    (ae_of_all _ hdom), (lpNorm_mono_real hm hdom).trans (by simpa using hn)⟩

theorem drift_moment (M : Model d) (hh : Scale h) (hH : 0 ≤ H)
    (hs : Orbital M h H) (hp : ∀ n, 0 < p n) (hp' : ∀ᶠ n in atTop, (p n : ℝ) ≤ 4 * h n ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (f : Point d → ℝ), Measurable f → ∀ C : ℝ, (∀ x, |f x| ≤ C) →
      let X := supError H (fun ω s => recordPredictiveDrift M H n ω s f)
      MemLp X (p n) (runLaw M.toSamplerData n) ∧
        lpNorm X (p n) (runLaw M.toSamplerData n) ≤ B*h n*C := by
  obtain ⟨W,hW,hword⟩ := record_orbit_two M hh hH hs hp hp'
  let b := wordOrbitDriftCoefficient H
  have hbn : 0 ≤ b := by dsimp [b,wordOrbitDriftCoefficient]; positivity
  refine ⟨b*(W*((1:ℝ)+1)^2)+2, by positivity, ?_⟩
  filter_upwards [hword,hh.pos,hh.grow.eventually (eventually_ge_atTop (3/Real.sqrt 2)),
    (atom_limit M hh hH hp hp').eventually (gt_mem_nhds zero_lt_one)] with n hw hn h3 hat
  have ha' : lpNorm (scaledAtom M H n) (p n) (runLaw M.toSamplerData n) ≤ h n :=
    ((div_lt_one hn).mp hat).le
  intro g hg C hC
  apply sup_moment_of_unit M n (recordPredictiveDrift M H n)
    (fun ω t f _ _ => recordPredictiveDrift_const_mul M H n ω t f) _ hg hC
  intro f hf hB X
  let F := fun i : Fin 2 => if i=0 then (fun _ : Point d => (1:ℝ)) else f
  have hm (i : Fin 2) : Measurable (F i) := by by_cases h : i=0 <;> simp [F,h,hf]
  have hb (i : Fin 2) (x) : |F i x| ≤ 1 := by by_cases h : i=0 <;> simp [F,h,hB]
  let N := population n
  let μ := runLaw M.toSamplerData n
  let U := fun ω => ⨆ s : ClockInterval H, wordOrbitRecord M F 1 n ω s
  let A := fun ω => Real.sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω
  let c := 3/Real.sqrt N
  let P := b • U + (A + fun _ => c)
  have hU := hw F hm hb 0 (by simp [F]) 1
  simp only [Nat.cast_one] at hU
  have hA : MemLp A (p n) μ := (lpNorm_scaled_historicalAtomMaximum_le_order M n (p n) (hp n) hH).1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hN : (2:ℝ) ≤ N := by dsimp [N,population]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsmall : c ≤ 3/Real.sqrt 2 := div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt hN)
  have hsum : MemLp P (p n) μ := (hU.1.const_smul b).add (hA.add (memLp_const c))
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hx (ω) : |X ω| ≤ P ω := by
    have hX0 : 0 ≤ X ω := Real.iSup_nonneg (fun _ : ClockInterval H => abs_nonneg _)
    rw [abs_of_nonneg hX0]
    apply ciSup_le
    intro s
    let z : WordOrbitIndex 2 0 := ⟨1,[],le_rfl⟩
    have hD := abs_recordPredictiveDrift_wordOrbit_le M hm hb 0 (by simp [F]) z ω s.2
    have he : wordOrbitTest M F z = f := by simp [wordOrbitTest,wordTest,z,F]
    rw [he] at hD
    have hu : wordOrbitRecord M F 1 n ω s ≤ U ω := le_ciSup (f := fun s : ClockInterval H => wordOrbitRecord M F 1 n ω s)
      ⟨_,forall_mem_range.mpr fun s => (wordOrbitRecord_bounds M hm hb 1 n ω s.2).2⟩ s
    exact hD.trans (add_le_add (mul_le_mul_of_nonneg_left hu hbn) le_rfl)
  refine ⟨hsum.mono' (measurable_sup_recordPredictiveDrift M n hf hB).aestronglyMeasurable (ae_of_all _ hx),
    (lpNorm_mono_real hsum hx).trans ?_⟩
  have hrest := (lpNorm_add_le (g := fun _ => c) hA (by exact_mod_cast hp n)).trans (add_le_add
    ha' (by simpa [(hp n).ne',Real.norm_eq_abs,abs_of_nonneg hc] using hsmall.trans h3))
  have hmain : lpNorm (b • U) (p n) μ ≤ b*(W*h n*((1:ℝ)+1)^2) := by
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hbn]
    exact mul_le_mul_of_nonneg_left hU.2 hbn
  exact (lpNorm_add_le (hU.1.const_smul b) (by exact_mod_cast hp n)).trans ((add_le_add hmain hrest).trans_eq (by ring))

end ParticleReview.Moderate
