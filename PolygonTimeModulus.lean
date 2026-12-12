module

public import Challenge
public import Mathlib.Topology.LocallyFinite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # G5.31 for the challenge polygon, including its shortened final cell -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {H : ℝ} {ι : Type*} {N : ℕ}

/-- The strict time modulus on the original observation interval. -/
def timeModulus (f : ClockInterval H → ℝ) (δ : ℝ) : ℝ :=
  ⨆ p : {p : ClockInterval H × ClockInterval H // dist p.1 p.2 < δ},
    dist (f p.1.1) (f p.1.2)

section
variable {f : ClockInterval H → ℝ}

theorem bddAbove_timeModulus (hf : ∃ B : ℝ, ∀ t, |f t| ≤ B) (δ : ℝ) :
    BddAbove (Set.range fun p : {p : ClockInterval H × ClockInterval H // dist p.1 p.2 < δ} =>
      dist (f p.1.1) (f p.1.2)) := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨B + B, ?_⟩
  rintro _ ⟨p,rfl⟩
  simp only [Real.dist_eq]
  exact (abs_sub _ _).trans (add_le_add (hB _) (hB _))

theorem dist_le_timeModulus (hf : ∃ B : ℝ, ∀ t, |f t| ≤ B)
    {δ : ℝ} {s t : ClockInterval H} (h : dist s t < δ) :
    dist (f s) (f t) ≤ timeModulus f δ :=
  le_ciSup (bddAbove_timeModulus hf δ) ⟨(s,t),h⟩

theorem timeModulus_le {δ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s t, dist s t < δ → dist (f s) (f t) ≤ C) : timeModulus f δ ≤ C := by
  unfold timeModulus
  exact Real.iSup_le (fun p => h _ _ p.2) hC

theorem timeModulus_nonneg (_hf : ∃ B : ℝ, ∀ t, |f t| ≤ B) (δ : ℝ) :
    0 ≤ timeModulus f δ := by
  unfold timeModulus
  exact Real.iSup_nonneg fun _ => dist_nonneg

end

/-- Every closed interval containing the nearby observations contains the polygon value. -/
theorem dist_polygon_le_of_nearby (hN : 0 < N) (w : ℝ → ι → ℝ)
    (i : ι) (t : ClockInterval H) {z C : ℝ}
    (h : ∀ u : ClockInterval H, dist u t ≤ 1 / (N : ℝ) → dist (w u i) z ≤ C) :
    dist (polygon H N w t i) z ≤ C := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  by_cases hlast : H = 0 ∨ (t : ℝ) = H
  · simp only [polygon, ite_eq_left hlast]
    exact h t (by rw [dist_self]; positivity)
  let k := ⌊(N : ℝ) * t⌋₊
  let a : ℝ := k / (N : ℝ)
  let b : ℝ := min H (((k : ℝ) + 1) / (N : ℝ))
  have hat : a ≤ t := (div_le_iff₀ hNR).mpr (by
    simpa [k, mul_comm] using Nat.floor_le (mul_nonneg hNR.le t.2.1))
  have htb : (t : ℝ) < b := lt_min (lt_of_le_of_ne t.2.2 (fun h => hlast (Or.inr h)))
    ((lt_div_iff₀ hNR).mpr (by simpa [k, mul_comm] using Nat.lt_floor_add_one ((N : ℝ) * t)))
  have hba : b ≤ a + 1 / N := by unfold b a; rw [← add_div]; exact min_le_right _ _
  have ha : dist (w a i) z ≤ C := h ⟨a,div_nonneg (Nat.cast_nonneg _) hNR.le, hat.trans t.2.2⟩
    (by change dist a (t : ℝ) ≤ _; rw [Real.dist_eq, abs_le]; constructor <;> linarith)
  have hb : dist (w b i) z ≤ C := h ⟨b,t.2.1.trans htb.le,min_le_left _ _⟩
    (by change dist b (t : ℝ) ≤ _; rw [Real.dist_eq, abs_le]; constructor <;> linarith)
  let θ := ((t : ℝ)-a) / (b-a)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr (hat.trans htb.le))
  have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr (hat.trans_lt htb))).mpr (by linarith)
  simp only [polygon, ite_eq_right hlast]
  change dist ((1-θ) * w a i + θ * w b i) z ≤ C
  rw [Real.dist_eq, show (1-θ) * w a i + θ * w b i - z =
    (1-θ) * (w a i - z) + θ * (w b i - z) by ring]
  rw [Real.dist_eq] at ha hb
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hθ0,abs_of_nonneg (sub_nonneg.mpr hθ1)]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ1))
    (mul_le_mul_of_nonneg_left hb hθ0)).trans_eq (by ring)

theorem polygon_error_le_timeModulus (hN : 0 < N) (w : ℝ → ι → ℝ)
    (i : ι) (hw : ∃ B : ℝ, ∀ t : ClockInterval H, |w t i| ≤ B) (t : ClockInterval H) :
    dist (polygon H N w t i) (w t i) ≤ timeModulus (fun u : ClockInterval H => w u i) (2 / N) := by
  apply dist_polygon_le_of_nearby hN
  intro u hu
  exact dist_le_timeModulus (f := fun u : ClockInterval H => w u i) hw
    (s := u) (t := t) (hu.trans_lt (div_lt_div_of_pos_right (by norm_num) (by positivity)))

theorem timeModulus_polygon_le (hN : 0 < N) (w : ℝ → ι → ℝ)
    (i : ι) (hw : ∃ B : ℝ, ∀ t : ClockInterval H, |w t i| ≤ B) (δ : ℝ) :
    timeModulus (fun t : ClockInterval H => polygon H N w t i) δ ≤
      timeModulus (fun t : ClockInterval H => w t i) (δ + 2 / N) := by
  apply timeModulus_le (timeModulus_nonneg hw _)
  intro s t hst
  apply dist_polygon_le_of_nearby hN
  intro u hu
  rw [dist_comm]
  apply dist_polygon_le_of_nearby hN
  intro v hv
  apply dist_le_timeModulus (f := fun u : ClockInterval H => w u i) hw (s := v) (t := u)
  rw [dist_comm u s] at hu
  rw [dist_comm s t] at hst
  linarith [dist_triangle v t s,dist_triangle v s u,show 2 / (N : ℝ) = 1 / N + 1 / N by ring]

private theorem polygon_eq_cell (hN : 0 < N) (w : ℝ → ι → ℝ) (k : ℕ)
    {t : ℝ} (ht : t ∈ Icc ((k : ℝ) / N) (min H (((k : ℝ) + 1) / N))) (i : ι) :
    let a := (k : ℝ) / N
    let b := min H (((k : ℝ) + 1) / N)
    let θ := (t-a)/(b-a)
    polygon H N w t i = (1-θ) * w a i + θ * w b i := by
  intro a b θ
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : a ≤ t := ht.1
  have hb : t ≤ b := ht.2
  have h0 : 0 ≤ t := (div_nonneg (Nat.cast_nonneg k) hN'.le).trans ha
  by_cases he : t = b
  · have hknot : polygon H N w t i = w t i := by
      by_cases hlast : H = 0 ∨ t = H
      · simp only [polygon,ite_eq_left hlast]
      have htb : t = ((k : ℝ) + 1) / N := by
        rcases min_choice H (((k : ℝ) + 1) / N) with h | h
        · exact (hlast (.inr (he.trans h))).elim
        · exact he.trans h
      have hgrid : (N : ℝ) * t = ((k + 1 : ℕ) : ℝ) := by rw [htb]; push_cast; field_simp
      simp only [polygon,ite_eq_right hlast,hgrid,Nat.floor_natCast]
      simp only [Nat.cast_add,Nat.cast_one,
        ← htb,sub_self,zero_div,sub_zero,one_mul,zero_mul,add_zero]
    rw [hknot]
    by_cases hab : b = a
    · have hθ : θ = 0 := by simp [θ,he,hab]
      simp [hθ,he,hab]
    · have hθ : θ = 1 := by unfold θ; rw [he,div_self (sub_ne_zero.mpr hab)]
      simp [hθ,he]
  have htb := lt_of_le_of_ne hb he
  have hlast : ¬(H = 0 ∨ t = H) := by
    have hh : t < H := htb.trans_le (min_le_left _ _)
    intro h; rcases h with h|h <;> linarith
  have hk : ⌊(N : ℝ) * t⌋₊ = k := by
    apply (Nat.floor_eq_iff (mul_nonneg hN'.le h0)).mpr
    rw [mul_comm]
    exact ⟨(div_le_iff₀ hN').mp ha,(lt_div_iff₀ hN').mp (htb.trans_le (min_le_right _ _))⟩
  simp only [polygon,ite_eq_right hlast,hk]
  rfl

theorem continuousOn_polygon (hN : 0 < N) (H : ℝ) (w : ℝ → ι → ℝ) :
    ContinuousOn (polygon H N w) (Icc 0 H) := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  let K := ⌊(N : ℝ) * H⌋₊ + 1
  let cell (k : Fin K) := Icc ((k.val : ℝ) / N) (min H (((k.val : ℝ) + 1) / N))
  have hcover : Icc 0 H ⊆ ⋃ k, cell k := by
    intro t ht
    let k := ⌊(N : ℝ) * t⌋₊
    have hk : k < K := Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 hNR.le))
    refine mem_iUnion.mpr ⟨⟨k,hk⟩,(div_le_iff₀ hNR).mpr ?_,le_min ht.2 ((le_div_iff₀ hNR).mpr ?_)⟩
    · rw [mul_comm]; exact Nat.floor_le (mul_nonneg hNR.le ht.1)
    · rw [mul_comm]; exact (Nat.lt_floor_add_one _).le
  refine ContinuousOn.mono ((locallyFinite_of_finite cell).continuousOn_iUnion
    (fun _ => isClosed_Icc) ?_) hcover
  intro k
  apply continuousOn_pi.mpr
  intro i
  let a := (k.val : ℝ) / N
  let b := min H (((k.val : ℝ) + 1) / N)
  let θ := fun t => (t-a)/(b-a)
  have hc : Continuous (fun t => (1-θ t)*w a i + θ t*w b i) := by unfold θ; fun_prop
  exact hc.continuousOn.congr fun _ ht => polygon_eq_cell hN w k ht i

def polygonPath (hN : 0 < N) (H : ℝ) (w : ℝ → ι → ℝ) : C(ClockInterval H, ι → ℝ) :=
  ⟨fun t => polygon H N w t, continuousOn_iff_continuous_domRestrict.mp (continuousOn_polygon hN H w)⟩

theorem measurable_polygonPath [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    (hN : 0 < N) (w : Ω → ℝ → ι → ℝ)
    (hw : ∀ t ∈ Icc 0 H, ∀ i, Measurable (fun ω => w ω t i)) :
    Measurable (fun ω => polygonPath hN H (w ω)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro i
  let k := ⌊(N : ℝ) * t⌋₊
  let a := (k : ℝ) / N
  let b := min H (((k : ℝ) + 1) / N)
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have h : (t : ℝ) ∈ Icc a b := by
    refine ⟨(div_le_iff₀ hNR).mpr ?_,le_min t.2.2 ((le_div_iff₀ hNR).mpr ?_)⟩
    · rw [mul_comm]; exact Nat.floor_le (mul_nonneg hNR.le t.2.1)
    · rw [mul_comm]; exact (Nat.lt_floor_add_one _).le
  change Measurable (fun ω => polygon H N (w ω) t i)
  simp_rw [fun ω => polygon_eq_cell hN (w ω) k h i]
  exact (measurable_const.mul (hw a ⟨div_nonneg (Nat.cast_nonneg _) hNR.le,h.1.trans t.2.2⟩ i)).add
    (measurable_const.mul (hw b ⟨t.2.1.trans h.2,min_le_left _ _⟩ i))

section
variable [Fintype ι]

/-- Strict modulus in the maximum norm, taking the finite coordinate supremum last. -/
def vectorTimeModulus (H : ℝ) (w : ℝ → ι → ℝ) (δ : ℝ) : ℝ :=
  ⨆ i, timeModulus (fun t : ClockInterval H => w t i) δ

theorem pathSup_polygon_error_le (hN : 0 < N) (w : ℝ → ι → ℝ)
    (hw : ∀ i, ∃ B : ℝ, ∀ t : ClockInterval H, |w t i| ≤ B) :
    pathSup H (w - polygon H N w) ≤ vectorTimeModulus H w (2/N) := by
  have h0 : 0 ≤ vectorTimeModulus H w (2/N) :=
    Real.iSup_nonneg fun i => timeModulus_nonneg (hw i) _
  refine Real.iSup_le (fun t => (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_) h0
  rw [Pi.sub_apply,Pi.sub_apply,← dist_eq_norm,dist_comm]
  exact (polygon_error_le_timeModulus hN w i (hw i) t).trans
    (le_ciSup (f := fun j => timeModulus (fun u : ClockInterval H => w u j) (2/N))
      (finite_range _).bddAbove i)

theorem vectorTimeModulus_polygon_le (hN : 0 < N) (w : ℝ → ι → ℝ)
    (hw : ∀ i, ∃ B : ℝ, ∀ t : ClockInterval H, |w t i| ≤ B) (δ : ℝ) :
    vectorTimeModulus H (polygon H N w) δ ≤ vectorTimeModulus H w (δ + 2/N) := by
  refine Real.iSup_le (fun i => (timeModulus_polygon_le hN w i (hw i) δ).trans ?_)
    (Real.iSup_nonneg fun i => timeModulus_nonneg (hw i) _)
  exact le_ciSup (f := fun j => timeModulus (fun u : ClockInterval H => w u j) (δ + 2/N))
    (finite_range _).bddAbove i

theorem pathSup_polygon_le (hN : 0 < N) (w : ℝ → ι → ℝ)
    (hw : BddAbove (range fun t : ClockInterval H => ‖w t‖)) :
    pathSup H (polygon H N w) ≤ pathSup H w := by
  have h0 : 0 ≤ pathSup H w := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun t => (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_) h0
  rw [← dist_zero_right]
  apply dist_polygon_le_of_nearby hN
  intro u _
  rw [dist_zero_right]
  exact (norm_le_pi_norm _ i).trans (le_ciSup hw u)

end
end NestedSampling
