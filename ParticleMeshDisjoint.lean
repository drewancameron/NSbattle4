module

public import ParticleMeshTransform
public import ParticleMeshFamily
public import ParticleMeshCross

/-! # Joint Laplace and Fourier transforms on the original Gaussian row

The half-open intervals of rescaled rank are deterministic and pairwise
disjoint. They may touch, have zero width or carry a zero parameter.
Every completed rank total is read at the same measurable late index.
The corrected evidence is always taken at the uncapped strict hit. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {x : Point d} {l a b c t u : ℝ}

theorem meshTest_terminal (hx : M.V x = 0) (hl : 0 ≤ l) (ha : l ≤ a) (ht : 0 ≤ t) :
    MeshCountTest M l a t (meshTest hx hl ha ht) :=
  fun j => Eventually.of_forall (meshFlow_terminal M x l a j t)

private theorem factor_disjoint (M : Model d) (x : Point d) (j : ℕ) (t u : ℝ)
    (h : a ≤ b ∨ c ≤ l) (n : ℕ) (y : Point d) :
    meshFactor M x l a j t n y = 1 ∨ meshFactor M x b c j u n y = 1 := by
  by_cases hy : population n * M.mass y ∈ Set.Ico l a
  · have hz : population n * M.mass y ∉ Set.Ico b c := fun hz =>
      h.elim (fun e => hy.2.not_ge (e.trans hz.1)) (fun e => hz.2.not_ge (e.trans hy.1))
    exact Or.inr (by simp [meshFactor, meshCell, hz])
  exact Or.inl (by simp [meshFactor, meshCell, hy])

private theorem cross_disjoint (hx : M.V x = 0) (hl : 0 ≤ l) (ha : l ≤ a)
    (hb : 0 ≤ b) (hc : b ≤ c) (ht : 0 ≤ t) (hu : 0 ≤ u) (j : ℕ) (h : a ≤ b ∨ c ≤ l) :
    (meshTest hx hl ha ht j).SmallCross (meshTest hx hb hc hu j) := by
  rcases h with h|h
  · exact meshIntervalFlow_cross M x hl ha h hc j ht hu
  apply MeshTest.SmallCross.symm
  exact meshIntervalFlow_cross M x hb hc h ha j hu ht

variable {ι : Type} [DecidableEq ι] {L A T : ι → ℝ}
  {δ : ℕ → ℝ}

/-- The transform on a finite set of disjoint rank intervals factors into the
individual interval transforms and the Fourier transform of the Gaussian. -/
theorem mesh_disjoint_joint (M : Model d) (hx : M.V x = 0) (s : Finset ι)
    (hl : ∀ i, 0 ≤ L i) (ha : ∀ i, L i ≤ A i) (ht : ∀ i, 0 ≤ T i)
    (hd : ∀ i j, i ≠ j → A i ≤ L j ∨ A j ≤ L i)
    {K : ∀ n, Noise M.toSamplerData n → ℕ} (hm : ∀ n, Measurable (K n)) (hk : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n j ≤ K n ω)
    (hδ : ∀ n, 0 < δ n) (h0 : Tendsto δ atTop (𝓝 0)) (r : ℝ) :
    Tendsto (fun n => ∫ ω, (∏ i ∈ s, meshIntervalLaplace M (L i) (A i) (T i) n ω (K n ω)) *
      Complex.exp ((r * (Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))
        : ℝ) * Complex.I) ∂runLaw M.toSamplerData n) atTop
      (𝓝 ((∏ i ∈ s, (Real.exp (-(A i-L i) * meshExponent M x (T i)) : ℂ)) *
        (Real.exp (-(r^2/2) * lateVariance M) : ℂ))) := by
  let B := fun i => meshTest hx (hl i) (ha i) (ht i)
  let F := fun i n ω => meshIntervalLaplace M (L i) (A i) (T i) n ω (K n ω)
  have hf (i n) : Measurable (F i n) := measurable_meshIntervalLaplace M _ _ _ n (hm n)
  have bf (i n ω) : ‖F i n ω‖ ≤ 1 := meshIntervalLaplace_le M (ha i) (ht i) n ω _
  obtain ⟨P,hP⟩ := mesh_family_approx (M := M) s B F
    (fun i => meshCentre M x (L i) (A i) (T i))
    (fun i => (Real.exp (-(A i-L i) * meshExponent M x (T i)) : ℂ)) hf bf
    (fun i => meshTest_centre hx (hl i) (ha i) (ht i))
    (fun i => meshCentre_limit M x (L i) (A i) (ht i))
    (fun j i k h => cross_disjoint hx (hl i) (ha i) (hl k) (ha k) (ht i) (ht k) j (hd i k h))
    (fun j i k h => factor_disjoint M x j (T i) (T k) (hd i k h))
    (fun i _ he => (meshTest_terminal hx (hl i) (ha i) (ht i)).late (hl i) (ha i) (ht i) hm hk he)
  refine mesh_remainder_joint M hδ h0 P ?_ hP r
  intro n
  exact .of_bound (Finset.measurable_fun_prod _ (fun i _ => hf i n)).aestronglyMeasurable 1
    (ae_of_all _ fun ω => mesh_prod_norm_le _ _ (fun i _ => bf i n ω))

end ParticleReview.Shrinking
