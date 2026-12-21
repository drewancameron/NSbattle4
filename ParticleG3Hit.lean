module

public import ParticleG3Read
public import ParticleG3Limit
public import ParticleG3Uniform
import all ParticleFamilyHit

/-! # G3. Reading mixed products at capped hits and deterministic endpoints

The two observation times may depend on the same stream. Both are in
the closed square, including misses at the cap. Apply the uniform estimate
there and then the deterministic modulus of the covariance in each argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {H b c C D : ℝ} {f g : Point d → ℝ}

theorem g3ReadTime_limit (hrev : S.Reversible) (hb : b ∈ Icc 0 H) (i : G3Kind) :
    RowL2 M (fun n ω => g3ReadTime S H i b n ω - b) := by
  cases i with
  | cut => exact hitTime_limit S hrev hb
  | total =>
    exact ((hitTime_limit S hrev hb).const_mul 0).congr fun n ω => by simp [g3ReadTime]

theorem measurable_g3Read (H b c : ℝ) (i j : G3Kind) (n : ℕ)
    {V : Noise M.toSamplerData n → ℝ → ℝ → ℝ}
    (hm : ∀ t u, Measurable (fun ω => V ω t u)) :
    Measurable (fun ω => V ω (g3ReadTime S H i b n ω) (g3ReadTime S H j c n ω)) := by
  let read (q : G3Kind) (r t : ℝ) := match q with | .cut => t | .total => r
  have h := measurable_at_hits S H b c n
    (V := fun ω t u => V ω (read i b t) (read j c u)) (fun _ _ => hm _ _)
  cases i <;> cases j <;> exact h

private theorem target_read (hrev : S.Reversible) (hb : b ∈ Icc 0 H) (hc : c ∈ Icc 0 H)
    (i j : G3Kind) {X Y : G3Array M} {K : ℝ → ℝ → ℝ}
    (hx : G3Observed S H X C) (hy : G3Observed S H Y D) (h : G3PairLLN H X Y K) :
    RowL2 M (fun n ω => K (g3ReadTime S H i b n ω) (g3ReadTime S H j c n ω) - K b c) := by
  let A := 12 * (C*D)^2 * Real.exp (2*H*(2^(3:ℕ)-1))
  apply of_square_dom (((g3ReadTime_limit S hrev hb i).abs.add
    (g3ReadTime_limit S hrev hc j).abs).const_mul (2*A))
  · exact fun n => measurable_g3Read S H b c i j n
      (V := fun _ t u => K t u - K b c) (fun _ _ => measurable_const)
  intro n ω
  let t := g3ReadTime S H i b n ω
  let u := g3ReadTime S H j c n ω
  have ht : t ∈ Icc 0 H := g3ReadTime_mem S hb i n ω
  have hu : u ∈ Icc 0 H := g3ReadTime_mem S hc j n ω
  have h₁ : (K t u - K b u)^2 ≤ A * |t-b| :=
    (g3GramTarget_modulus S hx hy h ht hb hu).trans_eq (by unfold A; ring)
  have h₂ : (K b u - K b c)^2 ≤ A * |u-c| :=
    (g3GramTarget_modulus S hy hx h.swap hu hc hb).trans_eq (by unfold A; ring)
  change (K t u - K b c)^2 ≤ 2*A * (|t-b| + |u-c|)
  nlinarith only [h₁,h₂,sq_nonneg ((K t u - K b u) - (K b u - K b c))]

/-- G3 at either a capped clearance or a fixed completed total in each slot. -/
theorem g3Gram_read (hrev : S.Reversible)
    (hb : b ∈ Icc 0 H) (hc : c ∈ Icc 0 H) (i j : G3Kind)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    RowL2 M (fun n ω => g3Gram (g3Score S i f) (g3Score S j g) n ω
      (g3ReadTime S H i b n ω) (g3ReadTime S H j c n ω) - g3Target S i f j g b c) := by
  have hH := hb.1.trans hb.2
  obtain ⟨_,hx⟩ := g3Observed_score S hH i hf bf
  obtain ⟨_,hy⟩ := g3Observed_score S hH j hg bg
  have h : G3PairLLN H (g3Score S i f) (g3Score S j g) (g3Target S i f j g) :=
    g3PairLLN S hrev hH i j hf hg bf bg
  have hp := g3Gram_uniform S hH hx hy h
  let E (n : ℕ) (ω : Noise M.toSamplerData n) t u :=
    g3Gram (g3Score S i f) (g3Score S j g) n ω t u - g3Target S i f j g t u
  have hm n := measurable_g3Read S H b c i j n (V := E n)
    (fun t u => ((Finset.measurable_fun_sum _ fun a _ =>
      (measurable_g3Score S i hf n (completed n t) a).mul
        (measurable_g3Score S j hg n (completed n u) a)).div_const _).sub_const _)
  have he := hp.rowL2.of_dom (fun n => (hm n).aestronglyMeasurable)
    (fun n ω => le_ciSup (hp.1 n ω)
      (⟨_,g3ReadTime_mem S hb i n ω⟩, ⟨_,g3ReadTime_mem S hc j n ω⟩))
  exact (he.add (target_read S hrev hb hc i j hx hy h)).congr fun _ _ => sub_add_sub_cancel ..

end ParticleReview
