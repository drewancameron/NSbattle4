module

public import ParticleFloorOrbitDrift
public import ParticleAdaptiveOrbitMoment
public import OrbitDepthClosure

/-! # Fixed-row depth closure for adaptive walks

G3.40–43 and G4.21 conditional on a quadratic source moment estimate.
The depth limit is taken at fixed row size before bounding all rows. -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : FloorWalkFamily M P)

/-- For G4.21 apply G3.40 on every run, take the time supremum on that row, then pass
to the depth limit using the source, atom and finite-row bounds. -/
theorem floorWordOrbitRecord_moment_of_recursion_order {p : ENNReal} (hp : 1 ≤ p)
    [NeZero m]
    {F : Fin m → Point d → ℝ} (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (n : ℕ) {H b B E : ℝ} (hH : 0 ≤ H) (hb' : 0 ≤ b) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (err : Noise M.toSamplerData n → ℝ) (herr : MemLp err p (runLaw M.toSamplerData n))
    (herrNorm : lpNorm err p (runLaw M.toSamplerData n) ≤ E) (herrPos : ∀ ω, 0 ≤ err ω)
    (hsrc : ∀ k, MemLp (S.floorWordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.floorWordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2)
    (hI : ∀ k ω t, t ∈ Icc 0 H → IntervalIntegrable (S.floorWordOrbitRecord W F k n ω) volume 0 t)
    (hrec : ∀ k ω t, t ∈ Icc 0 H → S.floorWordOrbitRecord W F k n ω t ≤
      (S.floorWordOrbitSource W F k n H ω + err ω) + b * ∫ s in 0..t, S.floorWordOrbitRecord W F (k+1) n ω s)
    (j : ℕ) :
    let X := fun ω => ⨆ t : ClockInterval H, S.floorWordOrbitRecord W F j n ω t
    let a := b*H
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      Real.exp a*(B*(((j:ℝ)+1)^2+2*((j:ℝ)+1)*a+a^2+a)+E) := by
  intro X a
  let : Nonempty (ClockInterval H) := ⟨⟨0, le_rfl,hH⟩⟩
  let U := 2 * Real.sqrt (population n) * (1+H)
  let A (k : ℕ) := S.floorWordOrbitSource W F k n H + err
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hA (k : ℕ) (ω) : 0 ≤ A k ω := add_nonneg (S.floorWordOrbitSource_bounds W hf hb k n ω hH).1 (herrPos ω)
  apply lpNorm_le_of_orbit_depth_expansion_order hp (runLaw M.toSamplerData n) (mul_nonneg hb' hH) hU hB hE j X
    (S.measurable_floorWordOrbitRecord_time_sup W hf hb _ _ hH).aestronglyMeasurable A
    (fun k => (hsrc k).1.add herr)
  · intro k
    exact (lpNorm_add_le (hsrc k).1 hp).trans (add_le_add (hsrc k).2 herrNorm)
  · intro k ω
    have hD j (v : ClockInterval H) := S.floorWordOrbitRecord_bounds W hf hb j n ω v.property
    have hX : 0 ≤ X ω := Real.iSup_nonneg (fun v : ClockInterval H => (hD j v).1)
    rw [abs_of_nonneg hX]
    apply ciSup_le
    intro t
    have hw (i : ℕ) : orbitDepthWeight b t i ≤ orbitDepthWeight a 1 i := by
      unfold orbitDepthWeight
      rw [mul_one]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hb' t.2.1)
        (mul_le_mul_of_nonneg_left t.2.2 hb') i) (by positivity)
    apply (orbit_depth_expansion hb' (fun j => S.floorWordOrbitRecord W F j n ω) (fun i => A i ω)
      (fun j s hs => (S.floorWordOrbitRecord_bounds W hf hb j n ω hs).2)
      (fun j => hI j ω) (fun j => hrec j ω) j k t.2).trans
    exact add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (hA _ _))
      (mul_le_mul_of_nonneg_right (hw k) hU)

/-- The explicit factorial-series bound for one row and one leaf family. -/
theorem floorWordOrbitRecord_uniform_of_source [NeZero m] {H : ℝ} (hsel : S.FloorSelects W H)
    {F : Fin m → Point d → ℝ} (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1) (k n p : ℕ) (hp : 0 < p)
    (hH : 0 ≤ H) {D : ℝ}
    (hAtom : ∀ n, let N := population n
                  let A := fun ω => Real.sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω
                  MemLp A p (runLaw M.toSamplerData n) ∧ lpNorm A p (runLaw M.toSamplerData n) ≤ D) {B : ℝ} (hB : 0 ≤ B)
    (hsrc : ∀ j, MemLp (S.floorWordOrbitSource W F j n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.floorWordOrbitSource W F j n H) p (runLaw M.toSamplerData n) ≤ B*((j:ℝ)+1)^2) :
    let X := fun ω => ⨆ t : ClockInterval H, S.floorWordOrbitRecord W F k n ω t
    let a := wordOrbitDriftCoefficient H * H
    let errB := H * (D + 3/Real.sqrt 2)
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      Real.exp a*(B*(((k:ℝ)+1)^2+2*((k:ℝ)+1)*a+a^2+a)+errB) := by
  have bpos : 0 ≤ wordOrbitDriftCoefficient H := by unfold wordOrbitDriftCoefficient; positivity
  obtain ⟨hm,he⟩ := S.wordOrbitDriftError_moments_of_atom n p hp hH (hAtom n)
  exact S.floorWordOrbitRecord_moment_of_recursion_order W
    (by exact_mod_cast hp : 1 ≤ (p:ENNReal)) hF hb n hH bpos hB (lpNorm_nonneg.trans he)
    _ hm he (S.wordOrbitDriftError_nonneg n hH) hsrc
    (fun j ω _ ht => S.intervalIntegrable_floorWordOrbitRecord W hF hb j n ω ht.1)
    (fun j ω _ ht => S.floorWordOrbitRecord_drift_recursion W hsel hF hb i₁ h₁ j n ω ht) k

/-- G4.21 given a single G4.18 bound for the whole leaf family. The constant
does not depend on row, depth, or the choice of bounded Borel leaves. -/
theorem floorWordOrbitRecord_uniform_order_of_source [NeZero m] {H : ℝ} (hsel : S.FloorSelects W H)
    (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) {D : ℝ}
    (hAtom : ∀ n, let N := population n
                  let A := fun ω => Real.sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω
                  MemLp A p (runLaw M.toSamplerData n) ∧ lpNorm A p (runLaw M.toSamplerData n) ≤ D) {B : ℝ} (hB : 0 ≤ B)
    (hsrc : ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n,
        MemLp (S.floorWordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (S.floorWordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (i₁ : Fin m), F i₁ = (fun _ => 1) → ∀ k n,
        let X := fun ω => ⨆ t : ClockInterval H, S.floorWordOrbitRecord W F k n ω t
        MemLp X p (runLaw M.toSamplerData n) ∧
        lpNorm X p (runLaw M.toSamplerData n) ≤ C*((k:ℝ)+1)^2 := by
  let a := wordOrbitDriftCoefficient H * H
  let errB := H * (D + 3/Real.sqrt 2)
  have bpos : 0 ≤ wordOrbitDriftCoefficient H := by unfold wordOrbitDriftCoefficient; positivity
  have ha : 0 ≤ a := mul_nonneg bpos hH
  have hE : 0 ≤ errB := lpNorm_nonneg.trans (S.wordOrbitDriftError_moments_of_atom 0 p hp hH (hAtom 0)).2
  refine ⟨Real.exp a * (B*(1+2*a+a^2+a)+errB), by positivity, ?_⟩
  intro F hF hb i₁ h₁ k n X
  obtain ⟨hmem,hn⟩ := S.floorWordOrbitRecord_uniform_of_source W hsel hF hb i₁ h₁ k n p hp hH hAtom hB
    (fun j => hsrc F hF hb j n)
  refine ⟨hmem,hn.trans ?_⟩
  rw [mul_assoc (Real.exp a), add_mul _ errB, mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos a).le
  have h₁' : 1 ≤ ((k:ℝ)+1)^2 := one_le_pow₀ (by simp)
  have h₂ : (k:ℝ)+1 ≤ ((k:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  apply add_le_add (mul_le_mul_of_nonneg_left _ hB) (le_mul_of_one_le_right hE h₁')
  rw [add_mul _ a (((k:ℝ)+1)^2), add_mul _ (a^2), add_mul 1, one_mul]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left h₂ (by positivity)))
    (le_mul_of_one_le_right (sq_nonneg _) h₁')) (le_mul_of_one_le_right ha h₁')

include W in
theorem measurable_floorCenteredRecord_unit_sup (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    Measurable (supError H (fun ω t => S.centeredRecord n ω t f)) := by
  let F := fun _ : Fin 1 => f
  have eqv (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
      S.floorWordOrbitRecord W F 0 n ω t = |S.centeredRecord n ω t f| := by
    apply le_antisymm
    · apply ciSup_le
      rintro ⟨i,w,hw⟩
      have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      simp [FloorWalkFamily.wordOrbitTest,he,FloorWalkFamily.wordTest,F]
    · exact S.le_floorWordOrbitRecord W (fun _ => hf) (fun _ => hb) ω t.2.1
        (⟨0,[],le_rfl⟩ : WalkOrbitIndex P 1 0)
  have Hm := S.measurable_floorWordOrbitRecord_time_sup W (F := F) (fun _ => hf) (fun _ => hb) 0 n hH
  change Measurable fun ω => ⨆ t : ClockInterval H, |S.centeredRecord n ω t f|
  simpa only [eqv] using Hm


section
variable {H : ℝ} (hsel : S.FloorSelects W H) (p : ℕ) (hp : 0 < p)
    (hH : 0 ≤ H) {D : ℝ}
    (hAtom : ∀ n, let N := population n
                  let A := fun ω => Real.sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω
                  MemLp A p (runLaw M.toSamplerData n) ∧ lpNorm A p (runLaw M.toSamplerData n) ≤ D) {B : ℝ} (hB : 0 ≤ B)
    (hsrc : ∀ (F : Fin 2 → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n,
        MemLp (S.floorWordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (S.floorWordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2)
include hsel hp hH hAtom hB hsrc

private theorem centeredRecord_unit_sup_bound (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    let X := supError H (fun ω t => S.centeredRecord n ω t f)
    let a := wordOrbitDriftCoefficient H * H
    let errB := H * (D + 3/Real.sqrt 2)
    MemLp X p (runLaw M.toSamplerData n) ∧
      lpNorm X p (runLaw M.toSamplerData n) ≤ Real.exp a*(B*(1+2*a+a^2+a)+errB) := by
  intro X a errB
  let F := fun i : Fin 2 => if i=0 then (fun _ : Point d => (1:ℝ)) else f
  have hF (i : Fin 2) : Measurable (F i) := by by_cases h : i=0 <;> simp [F,h,hf]
  have bF (i : Fin 2) (x) : |F i x| ≤ 1 := by by_cases h : i=0 <;> simp [F,h,hb]
  obtain ⟨hm,hL⟩ := S.floorWordOrbitRecord_uniform_of_source W hsel hF bF 0 (by simp [F]) 0 n
    p hp hH hAtom hB (fun j => hsrc F hF bF j n)
  norm_num only [Nat.cast_zero, zero_add, one_pow, mul_one] at hL
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hdom (ω : Noise M.toSamplerData n) :
      ‖X ω‖ ≤ ⨆ t : ClockInterval H, S.floorWordOrbitRecord W F 0 n ω t := by
    change ‖⨆ t : ClockInterval H, |S.centeredRecord n ω t f|‖ ≤ _
    rw [Real.norm_of_nonneg (Real.iSup_nonneg (f := fun t : ClockInterval H => |S.centeredRecord n ω t f|) fun _ => abs_nonneg _)]
    apply ciSup_le
    intro t
    have hz := S.le_floorWordOrbitRecord W hF bF ω t.2.1 (⟨1,[],le_rfl⟩ : WalkOrbitIndex P 2 0)
    have hval : F 1 = f := by simp [F]
    apply (show |S.centeredRecord n ω t f| ≤ S.floorWordOrbitRecord W F 0 n ω t by
      simpa only [FloorWalkFamily.wordOrbitTest,FloorWalkFamily.wordTest,refreshWordTest,hval] using hz).trans
    exact le_ciSup (f := fun t : ClockInterval H => S.floorWordOrbitRecord W F 0 n ω t)
      ⟨_,forall_mem_range.mpr fun t => (S.floorWordOrbitRecord_bounds W hF bF 0 n ω t.2).2⟩ t
  exact ⟨hm.mono' (S.measurable_floorCenteredRecord_unit_sup W n hH hf hb).aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real hm hdom).trans hL⟩

/-- G3.42 at any positive integer moment order, conditional on the two-leaf
source estimate. The supremum in time is taken before the row moment. -/
theorem floorCenteredRecord_sup_moment_of_source (n : ℕ)
    {g : Point d → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    let X := supError H (fun ω t => S.centeredRecord n ω t g)
    let a := wordOrbitDriftCoefficient H * H
    let errB := H * (D + 3/Real.sqrt 2)
    MemLp X p (runLaw M.toSamplerData n) ∧
      lpNorm X p (runLaw M.toSamplerData n) ≤ Real.exp a*(B*(1+2*a+a^2+a)+errB)*C := by
  intro X a errB
  have hc := (abs_nonneg _).trans (hb 0)
  let f := fun x => g x/C
  have hf : Measurable f := hg.div_const C
  have bf (x) : |f x| ≤ 1 := by
    rcases hc.eq_or_lt with rfl | hc
    · simp [f]
    · simp [f,abs_div,abs_of_pos hc,(div_le_one hc).2 (hb x)]
  have he (x) : C*f x = g x := by
    rcases hc.eq_or_lt with rfl | hc
    · simpa using (abs_nonpos_iff.mp (hb x)).symm
    · dsimp [f]; field_simp
  let Y := supError H (fun ω t => S.centeredRecord n ω t f)
  have hXY : X = C • Y := by
    funext ω
    change (⨆ t : ClockInterval H, |S.centeredRecord n ω t g|) = C*(⨆ t : ClockInterval H, |S.centeredRecord n ω t f|)
    rw [Real.mul_iSup_of_nonneg hc]
    apply iSup_congr
    intro t
    have h := S.centeredRecord_mul n ω t f C
    simp_rw [he] at h
    rw [h,abs_mul,abs_of_nonneg hc]
  obtain ⟨hmem,hbound⟩ := S.centeredRecord_unit_sup_bound W hsel p hp hH hAtom hB hsrc n hf bf
  rw [hXY]
  refine ⟨hmem.const_smul _,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hc,mul_comm _ C]
  exact mul_le_mul_of_nonneg_left hbound hc
end

end ParticleReview.AdaptiveRule
