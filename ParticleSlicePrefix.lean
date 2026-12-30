module

public import ParticlePoolHistory

/-! # Changing the birth rule below the current cut

Every label of the cloud has rank at most the current cut, so the direct
history reads the birth rule only at seeds weakly below the cut it passes.
Two rules which agree there along the first l events of one stream have the
same labelled history through entry l. Two rules whose birth laws agree
there, on possibly different noise spaces, have the same history law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice
open Menu Location

/-- The cut is the maximum rank of the cloud, for an arbitrary rank function. -/
theorem le_cut {E : Type*} (z : E → ℝ) {n : ℕ} (X : Label n → E) (o : OrderCode n)
    (i : Label n) : z (X i) ≤ Pool.cut z X o := by
  classical
  let σ := decodeOrder n o
  let f := fun j => 1 - z (X (σ j))
  let a := Finset.univ.inf' Finset.univ_nonempty f
  let ties := Finset.univ.filter (fun j => f j = a)
  have h : ties.Nonempty := by
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, he.symm⟩⟩
  have hm : f (ties.min' h) = a := (Finset.mem_filter.mp (Finset.min'_mem ties h)).2
  have hi : a ≤ f (σ.symm i) := Finset.inf'_le f (Finset.mem_univ _)
  have hc : Pool.cut z X o = z (X (σ (ties.min' h))) := rfl
  have hle : 1 - z (X (σ (ties.min' h))) ≤ 1 - z (X (σ (σ.symm i))) := hm.trans_le hi
  rw [Equiv.apply_symm_apply] at hle
  rw [hc]
  linarith

/-- Pathwise agreement through entry l when the two birth rules agree at
every seed weakly below the cut of each of the first l events. -/
theorem direct_prefix {E Ω : Type} {z : E → ℝ} {F G : ℝ → E → Ω → E} {n : ℕ}
    (ζ : Pool.DirectNoise E Ω n) (l : ℕ)
    (h : ∀ j < l, let p := Pool.directHistory z F n ζ j;
      ∀ x, z x ≤ Pool.cut z p.1 p.2.1 → ∀ e,
        F (Pool.cut z p.1 p.2.1) x e = G (Pool.cut z p.1 p.2.1) x e) :
    ∀ k ≤ l, Pool.directHistory z F n ζ k = Pool.directHistory z G n ζ k := by
  have hs : ∀ k ≤ l, pathState (Pool.directUpdate z F) ζ k =
      pathState (Pool.directUpdate z G) ζ k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hX := ih (Nat.le_of_succ_le hk)
      have hj : ∀ x, z x ≤ Pool.cut z (pathState (Pool.directUpdate z F) ζ k) (ζ.2 k).1 →
          ∀ e, F (Pool.cut z (pathState (Pool.directUpdate z F) ζ k) (ζ.2 k).1) x e =
            G (Pool.cut z (pathState (Pool.directUpdate z F) ζ k) (ζ.2 k).1) x e :=
        h k (Nat.lt_of_succ_le hk)
      change (Pool.directUpdate z F k (pathState (Pool.directUpdate z F) ζ k) (ζ.2 k)).1 =
        (Pool.directUpdate z G k (pathState (Pool.directUpdate z G) ζ k) (ζ.2 k)).1
      rw [← hX]
      exact congrArg (Function.update (pathState (Pool.directUpdate z F) ζ k)
        (victimRank z (pathState (Pool.directUpdate z F) ζ k) (ζ.2 k).1))
        (hj _ (le_cut z _ (ζ.2 k).1 _) (ζ.2 k).2.2)
  intro k hk
  change (pathState (Pool.directUpdate z F) ζ k,(ζ.2 k).1,(ζ.2 k).2.1) =
    (pathState (Pool.directUpdate z G) ζ k,(ζ.2 k).1,(ζ.2 k).2.1)
  rw [hs k hk]

variable {E Ω Ω' : Type} [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {z : E → ℝ} {F : ℝ → E → Ω → E} {G : ℝ → E → Ω' → E} {n : ℕ}

/-- One direct event has the same law under both rules when their birth laws
agree at every deletion order of this cloud and every seed below its cut. -/
theorem directUpdate_law (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω')
    [IsProbabilityMeasure ν] (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × E × Ω => F t.1 t.2.1 t.2.2))
    (hG : Measurable (fun t : ℝ × E × Ω' => G t.1 t.2.1 t.2.2)) (k : ℕ) (X : Label n → E)
    (hl : ∀ o x, z x ≤ Pool.cut z X o →
      μ.map (F (Pool.cut z X o) x) = ν.map (G (Pool.cut z X o) x)) :
    (Pool.directEventLaw μ n).map (Pool.directUpdate z F k X) =
      (Pool.directEventLaw ν n).map (Pool.directUpdate z G k X) := by
  have hf : Measurable (Pool.directUpdate z F k X) :=
    (Pool.measurable_directUpdate hz hF n k).of_uncurry_left
  have hg : Measurable (Pool.directUpdate z G k X) :=
    (Pool.measurable_directUpdate hz hG n k).of_uncurry_left
  rw [Pool.directEventLaw,Pool.directEventLaw]
  refine map_prod_eq _ _ _ hf hg fun o => ?_
  refine map_prod_eq _ _ _ (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left)
    fun i => ?_
  let v := victimRank z X o
  let x := X (v.succAbove i)
  let w := Pool.cut z X o
  let H := fun y : E => ((Function.update X v y,o,i) : (Label n → E) × OrderCode n × Fin (n+1))
  have hH : Measurable H := (measurable_update X).prodMk measurable_const
  have ha : Measurable (F w x) :=
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hb : Measurable (G w x) :=
    hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  change μ.map (H ∘ F w x) = ν.map (H ∘ G w x)
  rw [← Measure.map_map hH ha,← Measure.map_map hH hb]
  exact congrArg (Measure.map H) (hl o x (le_cut z X o _))

variable (π : Measure E) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Ω') [IsProbabilityMeasure ν]

/-- Equality of the whole labelled history law when the birth laws agree at
every level and every seed weakly below it. The rules are never read above
the current cut. -/
theorem direct_identical_le (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × E × Ω => F t.1 t.2.1 t.2.2))
    (hG : Measurable (fun t : ℝ × E × Ω' => G t.1 t.2.1 t.2.2))
    (hl : ∀ a x, z x ≤ a → μ.map (F a x) = ν.map (G a x)) (n : ℕ) :
    IdentDistrib (Pool.directHistory z F n) (Pool.directHistory z G n)
      (Pool.directLaw π μ n) (Pool.directLaw π ν n) := by
  refine ⟨(Pool.measurable_directHistory hz hF n).aemeasurable,
    (Pool.measurable_directHistory hz hG n).aemeasurable,?_⟩
  exact path_law (Measure.pi fun _ : Label n => π) (Pool.directEventLaw μ n)
    (Pool.directEventLaw ν n) (Pool.measurable_directUpdate hz hF n)
    (Pool.measurable_directUpdate hz hG n)
    (fun k X => directUpdate_law μ ν hz hF hG k X fun _ x hx => hl _ x hx)

/-- Equality of the whole labelled history law, including the order and
parent slot at every step, for two birth rules on different noise spaces
with the same birth law at every level and seed. -/
theorem direct_identical (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × E × Ω => F t.1 t.2.1 t.2.2))
    (hG : Measurable (fun t : ℝ × E × Ω' => G t.1 t.2.1 t.2.2))
    (hl : ∀ a x, μ.map (F a x) = ν.map (G a x)) (n : ℕ) :
    IdentDistrib (Pool.directHistory z F n) (Pool.directHistory z G n)
      (Pool.directLaw π μ n) (Pool.directLaw π ν n) :=
  direct_identical_le π μ ν hz hF hG (fun a x _ => hl a x) n

end ParticleReview.Slice
