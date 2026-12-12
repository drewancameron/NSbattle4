module

public import Challenge

/-! # Common time changes for finitely many crossings (Borel argument after G5.24)

On each stratum of fixed weak order, including both endpoints, one time
change aligns all labelled knots. Its uniform displacement is bounded by
the maximum displacement of a knot. This gives the clock part of J1Sequence
without using a characterization of the Borel sets of Skorokhod space.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace NestedSampling

private theorem matching_line (a b c d : ℝ) (h : a ≤ b ↔ c ≤ d) (k : b ≤ a ↔ d ≤ c) :
    ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ f a = c ∧ f b = d := by
  by_cases he : a = b
  · subst b
    have hd := le_antisymm (h.mp le_rfl) (k.mp le_rfl)
    exact ⟨fun t => t - a + c, by fun_prop, fun _ _ ht => by dsimp; linarith,
      by simp, by simpa using hd⟩
  have hp : 0 < (d - c) / (b - a) := by
    rcases lt_or_gt_of_ne he with hab | hab
    · exact div_pos (sub_pos.mpr (lt_of_not_ge (mt k.mpr hab.not_ge))) (sub_pos.mpr hab)
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (lt_of_not_ge (mt h.mpr hab.not_ge)))
        (sub_neg.mpr hab)
  refine ⟨fun t => (d - c) / (b - a) * (t - a) + c, by fun_prop,
    fun _ _ ht => add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right ht _) hp) _,
    by simp, ?_⟩
  dsimp only
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm he)), sub_add_cancel]

/-- At each knot i the minimum over all lines ij takes the prescribed value,
and at each other knot j that minimum is at most its prescribed value. -/
private theorem matching_extension {ι : Type*} [Fintype ι] [Nonempty ι]
    (x y : ι → ℝ) (ho : ∀ i j, x i ≤ x j ↔ y i ≤ y j) :
    ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ ∀ i, f (x i) = y i := by
  choose g hg hm ha hb using fun i j =>
    matching_line (x i) (x j) (y i) (y j) (ho i j) (ho j i)
  have hs : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  let u (i : ι) (t : ℝ) := Finset.univ.inf' hs (fun j => g i j t)
  have hu (i : ι) : StrictMono (u i) := by
    intro a b hab
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' hs (fun j => g i j b)
    exact (Finset.inf'_le (fun j => g i j a) hj).trans_lt ((hm i j hab).trans_eq he.symm)
  refine ⟨fun t => Finset.univ.sup' hs (fun i => u i t), ?_, ?_, fun j => le_antisymm ?_ ?_⟩
  · exact Continuous.finset_sup'_apply hs fun i _ =>
      Continuous.finset_inf'_apply hs fun j _ => hg i j
  · intro a b hab
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hs (fun i => u i a)
    exact he.trans_lt ((hu i hab).trans_le (Finset.le_sup' (fun i => u i b) hi))
  · exact Finset.sup'_le hs _ fun i _ =>
      (Finset.inf'_le (fun k => g i k (x j)) (Finset.mem_univ j)).trans_eq (hb i j)
  · apply le_trans _ (Finset.le_sup' (fun i => u i (x j)) (Finset.mem_univ j))
    exact Finset.le_inf' hs _ fun i _ => (ha j i).ge

variable {H : ℝ} {ι : Type*} [Finite ι]

/-- Realize a matching of labelled knots with a given uniform bound on shifts. -/
theorem exists_matching_clock (hH : 0 ≤ H) (x y : ι → ClockInterval H)
    (ho : ∀ i j, x i ≤ x j ↔ y i ≤ y j)
    (h0 : ∀ i, (x i : ℝ) = 0 ↔ (y i : ℝ) = 0)
    (h1 : ∀ i, (x i : ℝ) = H ↔ (y i : ℝ) = H)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, dist (x i : ℝ) (y i : ℝ) ≤ B) :
    ∃ c : ClockInterval H ≃o ClockInterval H,
      (∀ t : ClockInterval H, dist (t : ℝ) (c t : ℝ) ≤ B) ∧ ∀ i, c (x i) = y i := by
  let := Fintype.ofFinite ι
  let e (z : ι → ClockInterval H) : Option (Option ι) → ℝ
    | none => 0
    | some none => H
    | some (some i) => z i
  have he : ∀ i j, e x i ≤ e x j ↔ e y i ≤ e y j := by
    rintro (_ | _ | i) (_ | _ | j)
    · exact Iff.rfl
    · exact Iff.rfl
    · exact iff_of_true (x j).property.1 (y j).property.1
    · exact Iff.rfl
    · exact Iff.rfl
    · exact ⟨fun h => ((h1 j).mp (le_antisymm (x j).property.2 h)).ge,
        fun h => ((h1 j).mpr (le_antisymm (y j).property.2 h)).ge⟩
    · exact ⟨fun h => ((h0 i).mp (le_antisymm h (x i).property.1)).le,
        fun h => ((h0 i).mpr (le_antisymm h (y i).property.1)).le⟩
    · exact iff_of_true (x i).property.2 (y i).property.2
    · exact ho i j
  obtain ⟨f, hf, hm, hk⟩ := matching_extension _ _ he
  let g (t : ℝ) := max (t - B) (min (t + B) (f t))
  have hg : Continuous g := by unfold g; fun_prop
  have hgm : StrictMono g := fun _ _ h =>
    max_lt_max (sub_lt_sub_right h _) (min_lt_min (add_lt_add_left h _) (hm h))
  have hgk (i) : g (e x i) = e y i := by
    have hd : dist (e x i) (e y i) ≤ B := by
      rcases i with _ | _ | i
      · simpa [e] using hB
      · simpa [e] using hB
      · exact hb i
    rw [Real.dist_eq, abs_le] at hd
    unfold g
    rw [hk, min_eq_right (by linarith), max_eq_right (by linarith)]
  have hg0 : g 0 = 0 := hgk none
  have hgH : g H = H := hgk (some none)
  let c (t : ClockInterval H) : ClockInterval H :=
    ⟨g t, hg0.ge.trans (hgm.monotone t.property.1), (hgm.monotone t.property.2).trans hgH.le⟩
  have hcm : StrictMono c := fun _ _ h => hgm h
  have hcs : Function.Surjective c := by
    intro t
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hH hg.continuousOn
      (show (t : ℝ) ∈ Icc (g 0) (g H) by rw [hg0, hgH]; exact t.property)
    exact ⟨⟨s, hs⟩, Subtype.ext hst⟩
  refine ⟨StrictMono.orderIsoOfSurjective c hcm hcs, fun t => ?_,
    fun i => Subtype.ext (hgk (some (some i)))⟩
  change dist (t : ℝ) (g t) ≤ B
  rw [Real.dist_eq, abs_le]
  have hl : (t : ℝ) - B ≤ g t := le_max_left _ _
  have hr : g t ≤ t + B := max_le (by linarith) (min_le_left _ _)
  constructor <;> linarith

/-- Align all crossings by one sequence of clocks. Coincident knots stay
coincident, including any knots equal to the endpoints. -/
theorem exists_matching_clocks (hH : 0 ≤ H) (x : ι → ClockInterval H)
    (y : ℕ → ι → ClockInterval H)
    (hc : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)))
    (ho : ∀ n i j, x i ≤ x j ↔ y n i ≤ y n j)
    (h0 : ∀ n i, (x i : ℝ) = 0 ↔ (y n i : ℝ) = 0)
    (h1 : ∀ n i, (x i : ℝ) = H ↔ (y n i : ℝ) = H) :
    ∃ c : ℕ → (ClockInterval H ≃o ClockInterval H),
      TendstoUniformly (fun n t => ((c n t : ClockInterval H) : ℝ))
        (fun t => (t : ℝ)) atTop ∧ ∀ n i, c n (x i) = y n i := by
  let := Fintype.ofFinite ι
  let d (n : ℕ) : Option ι → ℝ
    | none => 0
    | some i => dist (x i : ℝ) (y n i : ℝ)
  have hs : (Finset.univ : Finset (Option ι)).Nonempty := Finset.univ_nonempty
  let B (n : ℕ) := Finset.univ.sup' hs (d n)
  have hB (n) : 0 ≤ B n := Finset.le_sup' (d n) (Finset.mem_univ none)
  have hb (n i) : dist (x i : ℝ) (y n i : ℝ) ≤ B n :=
    Finset.le_sup' (d n) (Finset.mem_univ (some i))
  choose c hdist hk using fun n =>
    exists_matching_clock hH x (y n) (ho n) (h0 n) (h1 n) (hB n) (hb n)
  refine ⟨c, Metric.tendstoUniformly_iff.mpr fun ε hε => ?_, hk⟩
  have h : ∀ᶠ n in atTop, ∀ i, d n i < ε := by
    apply eventually_all.mpr
    rintro (_ | i)
    · exact Eventually.of_forall fun _ => hε
    · filter_upwards [Metric.tendsto_nhds.mp (tendsto_subtype_rng.mp (hc i)) ε hε] with n hn
      exact (dist_comm _ _).trans_lt hn
  filter_upwards [h] with n hn t
  exact (hdist n t).trans_lt ((Finset.sup'_lt_iff hs).mpr fun i _ => hn i)

end NestedSampling
