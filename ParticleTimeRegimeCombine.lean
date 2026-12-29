module

public import ParticleTimeClosureDefs
public import ParticleTimeRegimeSplit
public import ParticleTimeRegimeFill

/-! # Every shrinking schedule from the four regimes

A row output `F n (δ n) (t n)` depends on the row, its tolerance and its exact
fluid crossing. The crossing is unique, so the output is a function of the row
and the tolerance alone. Convergence along every schedule in `Regime` then
follows from convergence along the schedules whose mesh ratio `N δ_N` diverges,
converges to a positive limit, or tends to zero with the time ratio
`occupancyTimeRatio` diverging or convergent.

The first split uses the mesh ratio. The missing rows are filled by
`1/√N`, `z/N` or `1/N²`. The second split uses the time ratio below the mesh,
which depends on one row only. Its fillers come from `fill_finite` and
`fill_escape`. At `d = 4b` the time ratio tends to zero, which excludes the
diverging case and forces the zero limit.
-/

@[expose] public section
noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d)

/-- The exact fluid crossing at a positive tolerance, and zero otherwise. -/
def crossingAt (x : ℝ) : ℝ :=
  if h : 0 < x then Classical.choose (exists_unique_evidenceCrossing M h) else 0

theorem crossingAt_spec {x : ℝ} (h : 0 < x) :
    0 < crossingAt M x ∧
      remainderCentre M (crossingAt M x) = x * deadCentre M (crossingAt M x) := by
  have hs := Classical.choose_spec (exists_unique_evidenceCrossing M h)
  rw [crossingAt, dite_eq_left h]
  exact ⟨hs.1, hs.2.1⟩

theorem crossingAt_unique {x s : ℝ} (h : 0 < x) (hs : 0 < s)
    (he : remainderCentre M s = x * deadCentre M s) : s = crossingAt M x := by
  have hc := Classical.choose_spec (exists_unique_evidenceCrossing M h)
  rw [crossingAt, dite_eq_left h]
  exact hc.2.2 s hs he

/-- A positive shrinking tolerance with its canonical crossing is admissible. -/
theorem regime_crossingAt {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (h0 : Tendsto δ atTop (𝓝 0))
    (hdim : 4*M.b ≤ (d:ℝ)) : Regime M δ (fun n => crossingAt M (δ n)) :=
  ⟨hδ, h0, fun n => crossingAt_spec M (hδ n), hdim⟩

theorem regime_population_pos (n : ℕ) : 0 < population n := by
  unfold population
  positivity

/-- A finite limit of the mesh ratio forces the tolerance to vanish. -/
theorem tendsto_zero_of_mesh {δ : ℕ → ℝ} {z : ℝ}
    (h : Tendsto (fun n => population n * δ n) atTop (𝓝 z)) : Tendsto δ atTop (𝓝 0) := by
  have hinv : Tendsto (fun n => (population n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp population_tendsto_atTop
  have h2 := hinv.mul h
  rw [zero_mul] at h2
  refine h2.congr fun n => ?_
  exact inv_mul_cancel_left₀ (regime_population_pos n).ne' (δ n)

/-- Patching two positive schedules gives a positive schedule. -/
theorem patch_pos {a c : ℕ → ℝ} {i : ℕ → ℕ} (hi : StrictMono i) (ha : ∀ n, 0 < a n)
    (hc : ∀ n, 0 < c n) (n : ℕ) : 0 < Function.extend i (a ∘ i) c n := by
  by_cases h : ∃ k, i k = n
  · obtain ⟨k, rfl⟩ := h
    rw [hi.injective.extend_apply]
    exact ha (i k)
  · rw [Function.extend_apply' _ _ _ h]
    exact hc n

/-- Positive shrinking tolerances realizing each limit of the mesh ratio. -/
theorem fill_mesh (l : Filter ℝ) (hl : l = atTop ∨ ∃ z : ℝ, 0 ≤ z ∧ l = 𝓝 z) :
    ∃ c : ℕ → ℝ, ((∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 0)) ∧
      Tendsto (fun n => population n * c n) atTop l := by
  rcases hl with rfl | ⟨z, hz, rfl⟩
  · have hsqrt : Tendsto (fun n => Real.sqrt (population n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp population_tendsto_atTop
    refine ⟨fun n => (Real.sqrt (population n))⁻¹,
      ⟨fun n => inv_pos.mpr (Real.sqrt_pos.mpr (regime_population_pos n)),
        tendsto_inv_atTop_zero.comp hsqrt⟩, hsqrt.congr fun n => ?_⟩
    have hs := Real.sqrt_pos.mpr (regime_population_pos n)
    rw [eq_mul_inv_iff_mul_eq₀ hs.ne']
    exact Real.mul_self_sqrt (regime_population_pos n).le
  · rcases hz.eq_or_lt with rfl | hzpos
    · have hmesh : Tendsto (fun n => population n * ((population n)^2)⁻¹) atTop (𝓝 0) := by
        refine (tendsto_inv_atTop_zero.comp population_tendsto_atTop).congr fun n => ?_
        have hn : population n ≠ 0 := (regime_population_pos n).ne'
        rw [Function.comp_apply]
        field_simp
      exact ⟨fun n => ((population n)^2)⁻¹,
        ⟨fun n => inv_pos.mpr (pow_pos (regime_population_pos n) 2),
          tendsto_zero_of_mesh hmesh⟩, hmesh⟩
    · have hmesh : Tendsto (fun n => population n * (z / population n)) atTop (𝓝 z) := by
        refine tendsto_const_nhds.congr fun n => ?_
        rw [mul_div_cancel₀ z (regime_population_pos n).ne']
      exact ⟨fun n => z / population n,
        ⟨fun n => div_pos hzpos (regime_population_pos n), tendsto_zero_of_mesh hmesh⟩, hmesh⟩

/-- Below the mesh, convergence along the schedules whose time ratio diverges
or converges gives convergence along every schedule. -/
theorem submesh_schedules {B : Type} [TopologicalSpace B] (f : ℕ → ℝ → B) (b : B)
    (hdim : 4*M.b ≤ (d:ℝ))
    (hlim : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) →
      Tendsto (fun n => population n * a n) atTop (𝓝 0) →
      (Tendsto (occupancyTimeRatio M a) atTop atTop ∨
        ∃ j, Tendsto (occupancyTimeRatio M a) atTop (𝓝 j)) →
      Tendsto (fun n => f n (a n)) atTop (𝓝 b))
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (h0 : Tendsto (fun n => population n * a n) atTop (𝓝 0)) :
    Tendsto (fun n => f n (a n)) atTop (𝓝 b) := by
  refine split_schedules f b
    (fun a => (∀ n, 0 < a n) ∧ Tendsto (fun n => population n * a n) atTop (𝓝 0))
    (fun n x => Real.sqrt (population n) /
      (population n * occupancyScale n x)^(peakExponent M))
    ?_ ?_ ?_ ?_ a ⟨ha, h0⟩
  · intro a c i hi ha hc
    exact ⟨patch_pos hi ha.1 hc.1,
      patch_limit (fun n x => population n * x) hi (ha.2.comp hi.tendsto_atTop) hc.2⟩
  · intro a _ n
    exact occupancyTimeRatio_pos M a n
  · intro a ha h
    exact hlim a ha.1 ha.2 h
  · intro a ha i hi l hl hten
    have hten' : Tendsto (fun k => occupancyTimeRatio M a (i k)) atTop l := hten
    have hD : (d:ℝ) = 4*M.b →
        Tendsto (fun k => occupancyTimeRatio M a (i k)) atTop (𝓝 0) := fun h =>
      (occupancyTimeRatio_zero M ha.1 ha.2 h.le).comp hi.tendsto_atTop
    rcases hl with rfl | ⟨j, rfl⟩
    · have hlt : 4*M.b < (d:ℝ) := lt_of_le_of_ne hdim fun h =>
        not_tendsto_atTop_of_tendsto_nhds (hD h.symm) hten'
      obtain ⟨c, hc, hc0, hcr⟩ := fill_escape M hlt
      exact ⟨c, ⟨hc, hc0⟩, hcr⟩
    · have hj : 0 ≤ j :=
        ge_of_tendsto' hten' fun k => (occupancyTimeRatio_pos M a (i k)).le
      obtain ⟨c, hc, hc0, hcr⟩ :=
        fill_finite M hdim j hj fun h => tendsto_nhds_unique hten' (hD h)
      exact ⟨c, ⟨hc, hc0⟩, hcr⟩

/-- A row output converges along every admissible shrinking schedule once it
converges along the schedules in the four regimes. -/
theorem all_schedules {d : ℕ} (M : Model d) {B : Type} [TopologicalSpace B]
    (F : ℕ → ℝ → ℝ → B) (b : B)
    (hlim : ∀ δ t, Regime M δ t →
      (Tendsto (fun n => population n * δ n) atTop atTop ∨
       (∃ z : ℝ, 0 < z ∧ Tendsto (fun n => population n * δ n) atTop (𝓝 z)) ∨
       (Tendsto (fun n => population n * δ n) atTop (𝓝 0) ∧
        (Tendsto (occupancyTimeRatio M δ) atTop atTop ∨ ∃ j, Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j)))) →
      Tendsto (fun n => F n (δ n) (t n)) atTop (𝓝 b))
    {δ t : ℕ → ℝ} (h : Regime M δ t) :
    Tendsto (fun n => F n (δ n) (t n)) atTop (𝓝 b) := by
  obtain ⟨hδ, h0, hcross, hdim⟩ := h
  have ht : ∀ n, t n = crossingAt M (δ n) := fun n =>
    crossingAt_unique M (hδ n) (hcross n).1 (hcross n).2
  have hmain : Tendsto (fun n => F n (δ n) (crossingAt M (δ n))) atTop (𝓝 b) := by
    refine split_schedules (fun n x => F n x (crossingAt M x)) b
      (fun a => (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0))
      (fun n x => population n * x) ?_ ?_ ?_ ?_ δ ⟨hδ, h0⟩
    · intro a c i hi ha hc
      exact ⟨patch_pos hi ha.1 hc.1,
        patch_limit (fun _ x => x) hi (ha.2.comp hi.tendsto_atTop) hc.2⟩
    · intro a ha n
      exact mul_pos (regime_population_pos n) (ha.1 n)
    · intro a ha hcase
      have hreg := regime_crossingAt M ha.1 ha.2 hdim
      rcases hcase with htop | ⟨z, hz⟩
      · exact hlim a _ hreg (Or.inl htop)
      · have hz0 : 0 ≤ z :=
          ge_of_tendsto' hz fun n => (mul_pos (regime_population_pos n) (ha.1 n)).le
        rcases hz0.eq_or_lt with rfl | hzpos
        · exact submesh_schedules M (fun n x => F n x (crossingAt M x)) b hdim
            (fun a' ha' h0' hr => hlim a' _
              (regime_crossingAt M ha' (tendsto_zero_of_mesh h0') hdim)
              (Or.inr (Or.inr ⟨h0', hr⟩))) a ha.1 hz
        · exact hlim a _ hreg (Or.inr (Or.inl ⟨z, hzpos, hz⟩))
    · intro a ha i hi l hl hten
      refine fill_mesh l ?_
      rcases hl with rfl | ⟨z, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨z, ge_of_tendsto' hten fun k =>
          (mul_pos (regime_population_pos (i k)) (ha.1 (i k))).le, rfl⟩
  exact hmain.congr fun n => by rw [ht n]

end ParticleReview.Shrinking.TimeClosure
