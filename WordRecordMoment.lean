module

public import WordOrbit
public import OrbitDepthClosure

/-! # The fixed-row depth argument for the actual record supremum (G3.40–43) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace NestedSampling
variable {d m : ℕ}

/-- For G4.21 apply G3.40 on every run, take the time supremum on that row, then pass
to the depth limit using the source, atom and finite-row bounds. -/
theorem wordOrbitRecord_moment_of_recursion_order {p : ENNReal} (hp : 1 ≤ p)
    [NeZero m] (M : Model d)
    {F : Fin m → Point d → ℝ} (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (n : ℕ) {H b B E : ℝ} (hH : 0 ≤ H) (hb' : 0 ≤ b) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (err : Noise M.toSamplerData n → ℝ) (herr : MemLp err p (runLaw M.toSamplerData n))
    (herrNorm : lpNorm err p (runLaw M.toSamplerData n) ≤ E) (herrPos : ∀ ω, 0 ≤ err ω)
    (hsrc : ∀ k, MemLp (wordOrbitSource M F k n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (wordOrbitSource M F k n H) p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2)
    (hI : ∀ k ω t, t ∈ Icc 0 H → IntervalIntegrable (wordOrbitRecord M F k n ω) volume 0 t)
    (hrec : ∀ k ω t, t ∈ Icc 0 H → wordOrbitRecord M F k n ω t ≤
      (wordOrbitSource M F k n H ω + err ω) + b * ∫ s in 0..t, wordOrbitRecord M F (k+1) n ω s)
    (j : ℕ) :
    let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F j n ω t
    let a := b*H
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      Real.exp a*(B*(((j:ℝ)+1)^2+2*((j:ℝ)+1)*a+a^2+a)+E) := by
  intro X a
  let : Nonempty (ClockInterval H) := ⟨⟨0, le_rfl,hH⟩⟩
  let U := 2 * Real.sqrt (population n) * (1+H)
  let A (k : ℕ) := wordOrbitSource M F k n H + err
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hA (k : ℕ) (ω) : 0 ≤ A k ω := add_nonneg (wordOrbitSource_bounds M hf hb k n ω hH).1 (herrPos ω)
  apply lpNorm_le_of_orbit_depth_expansion_order hp (runLaw M.toSamplerData n) (mul_nonneg hb' hH) hU hB hE j X
    (measurable_wordOrbitRecord_time_sup M hf hb _ _ hH).aestronglyMeasurable A
    (fun k => (hsrc k).1.add herr)
  · intro k
    exact (lpNorm_add_le (hsrc k).1 hp).trans (add_le_add (hsrc k).2 herrNorm)
  · intro k ω
    have hD j (v : ClockInterval H) := wordOrbitRecord_bounds M hf hb j n ω v.property
    have hX : 0 ≤ X ω := Real.iSup_nonneg (fun v : ClockInterval H => (hD j v).1)
    rw [abs_of_nonneg hX]
    apply ciSup_le
    intro t
    have hw (i : ℕ) : orbitDepthWeight b t i ≤ orbitDepthWeight a 1 i := by
      unfold orbitDepthWeight
      rw [mul_one]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hb' t.2.1)
        (mul_le_mul_of_nonneg_left t.2.2 hb') i) (by positivity)
    apply (orbit_depth_expansion hb' (fun j => wordOrbitRecord M F j n ω) (fun i => A i ω)
      (fun j s hs => (wordOrbitRecord_bounds M hf hb j n ω hs).2)
      (fun j => hI j ω) (fun j => hrec j ω) j k t.2).trans
    exact add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (hA _ _))
      (mul_le_mul_of_nonneg_right (hw k) hU)

/-- Apply G3.40 on every run, take the time supremum on that row, then pass
to the depth limit using the source, atom and finite-row bounds. -/
theorem wordOrbitRecord_moment_of_recursion [NeZero m] (M : Model d)
    {F : Fin m → Point d → ℝ} (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (n : ℕ) {H b B E : ℝ} (hH : 0 ≤ H) (hb' : 0 ≤ b) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (err : Noise M.toSamplerData n → ℝ) (herr : MemLp err 2 (runLaw M.toSamplerData n))
    (herrNorm : lpNorm err 2 (runLaw M.toSamplerData n) ≤ E) (herrPos : ∀ ω, 0 ≤ err ω)
    (hsrc : ∀ k, MemLp (wordOrbitSource M F k n H) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (wordOrbitSource M F k n H) 2 (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2)
    (hI : ∀ k ω t, t ∈ Icc 0 H → IntervalIntegrable (wordOrbitRecord M F k n ω) volume 0 t)
    (hrec : ∀ k ω t, t ∈ Icc 0 H → wordOrbitRecord M F k n ω t ≤
      (wordOrbitSource M F k n H ω + err ω) + b * ∫ s in 0..t, wordOrbitRecord M F (k+1) n ω s)
    (j : ℕ) :
    let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F j n ω t
    let a := b*H
    MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤
      Real.exp a*(B*(((j:ℝ)+1)^2+2*((j:ℝ)+1)*a+a^2+a)+E) :=
  wordOrbitRecord_moment_of_recursion_order (by norm_num : (1 : ENNReal) ≤ 2)
    M hf hb n hH hb' hB hE err herr herrNorm herrPos hsrc hI hrec j

end NestedSampling
