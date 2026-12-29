module

public import ParticleMeshShiftPower
public import ParticleMeshShiftSum
public import ParticleMeshMomentGrid

/-! # Separation of two translated strict-total grids

If the total near both origins is small, a fixed fraction of the
translation length can be spent shifting grid indices. The earlier
grid keeps at least half of each of the first shifted terms. Its later
terms cover the second grid up to the cost of changing the origin.
The cutoff R controls how often that cost is paid.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
namespace ParticleReview.Shrinking

private theorem shift_width_floor {a w : ℝ} (ha : 0 ≤ a) (hw : 0 < w) :
    ∃ q : ℕ, (q:ℝ)*w ≤ a ∧ a < ((q:ℝ)+1)*w :=
  ⟨⌊a/w⌋₊, (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg ha hw.le)),
    (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)⟩

private theorem shift_width_le {i q : ℕ} {a w : ℝ} (hw : 0 < w)
    (hi : i < q) (hq : (q:ℝ)*w ≤ a) : ((i:ℝ)+1)*w ≤ a :=
  (mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ q by exact_mod_cast Nat.succ_le_of_lt hi) hw.le).trans hq

private theorem shift_clipped {a b e : ℝ} (he : 0 ≤ e) (h : a ≤ b + e) :
    1 - min 1 b ≤ 1 - min 1 a + e := by
  rcases le_total 1 b with hb|hb
  · rw [min_eq_left hb]
    linarith only [min_le_left (1:ℝ) a,he]
  rw [min_eq_right hb]
  linarith only [min_le_right (1:ℝ) a,h]

private theorem shift_grid_row {p u R h d c w : ℝ} {m q L : ℕ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hu : 0 < u) (hR : 1 ≤ R)
    (hh : 0 < h) (hh1 : h ≤ 1) (hd1 : d ≤ 1) (hc : 0 ≤ c*h) (hc' : c*h ≤ u/2)
    (hw : 0 < w) (hq : (q:ℝ)*w ≤ d*h) (hL : (L:ℝ)*w ≤ R)
    (hL' : R < ((L:ℝ)+1)*w) (hm : R ≤ (m:ℝ)*w)
    (hpow : ∀ y : ℝ, 0 ≤ y → y ≤ R → (y+d*h)^(p⁻¹) ≤ y^(p⁻¹) + h)
    (Y : ℝ → ℝ) (l r : ℝ) (hY : Monotone Y) (hY0 : 0 ≤ Y 0)
    (hl : 0 ≤ l) (hlr : l+h ≤ r) (hsmall : Y (r+h) ≤ c*h) (hlarge : 2*u ≤ Y R) :
    (q:ℝ)*w/2 - (L:ℝ)*w*(c*h/u) ≤
      meshGrid p w m u (fun y => Y (l+y) - Y l) -
      meshGrid p w m u (fun y => Y (r+y) - Y r) := by
  let F z i := 1 - min 1 ((Y (z + meshLevel p w i) - Y z) / u)
  have hq' := hq.trans (mul_le_of_le_one_left hh.le hd1)
  have hqm : q ≤ m := Nat.cast_le.mp (le_of_mul_le_mul_right
    (hq'.trans (hh1.trans (hR.trans hm))) hw)
  have hLm : L ≤ m := Nat.cast_le.mp (le_of_mul_le_mul_right (hL.trans hm) hw)
  have hpow' := (one_le_inv₀ hp).mpr hp1
  have hlow (z : ℝ) (hz : z ≤ r) : Y z ≤ c*h :=
    (hY (hz.trans (le_add_of_nonneg_right hh.le))).trans hsmall
  have htail (z : ℝ) (hz0 : 0 ≤ z) (hz : z ≤ r) (i : ℕ) (hi : L ≤ i) :
      F z i = 0 := by
    have hcap : R ≤ ((i:ℝ)+1)*w := hL'.le.trans
      (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hi) le_rfl) hw.le)
    have hlevel : R ≤ meshLevel p w i :=
      hcap.trans (self_le_rpow_of_one_le (hR.trans hcap) hpow')
    have hy := hlarge.trans (hY (hlevel.trans (le_add_of_nonneg_left hz0)))
    have h1 : 1 ≤ (Y (z + meshLevel p w i) - Y z) / u :=
      (one_le_div hu).mpr (by linarith only [hy,hlow z hz,hc',hu])
    exact sub_eq_zero.mpr (min_eq_left h1).symm
  have hlr' := (le_add_of_nonneg_right hh.le).trans hlr
  have hfirst (i) (hi : i < q) : 1/2 ≤ F l i := by
    have hy := shift_width_le hw hi hq'
    have hlevel : meshLevel p w i ≤ h :=
      (rpow_le_self_of_le_one (by positivity) (hy.trans hh1) hpow').trans hy
    have hle := hlow _ ((add_le_add le_rfl hlevel).trans hlr)
    have h1 : (Y (l + meshLevel p w i) - Y l) / u ≤ 1/2 :=
      (div_le_iff₀ hu).mpr (by linarith only [hle,hc',hY0.trans (hY hl)])
    unfold F
    linarith only [(min_le_right (1:ℝ) _).trans h1]
  have hclose (i) (hi : i < L) : F r i ≤ F l (i+q) + c*h/u := by
    have hy := shift_width_le hw hi hL
    have hs : meshLevel p w (i+q) ≤ meshLevel p w i + h := by
      refine (rpow_le_rpow (by positivity) ?_ (inv_pos.mpr hp).le).trans
        (hpow _ (by positivity) hy)
      rw [Nat.cast_add]
      linarith only [hq]
    have hy' := hY (show l + meshLevel p w (i+q) ≤ r + meshLevel p w i by
      linarith only [hlr,hs])
    apply shift_clipped (div_nonneg hc hu.le)
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (by linarith only [hy',hlow r le_rfl,hY0.trans (hY hl)]) hu.le
  exact mesh_shift_sum (f := F l) (g := F r) hw.le hqm hLm
    (fun _ => sub_nonneg.mpr (min_le_left ..)) hfirst hclose
    (htail r (hl.trans hlr') le_rfl) (fun i hi => htail l hl hlr' i (hLm.trans hi))

/-- A common increment budget separates every pair of eligible shifts.
The positive separation is independent of the grid once the mesh is fine. -/
theorem mesh_shift_gap {p u R : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hu : 0 < u) (hR : 1 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ j in atTop, ∀ (Y : ℝ → ℝ) (l r : ℝ), Monotone Y → 0 ≤ Y 0 → 0 ≤ l →
      l+h ≤ r → Y (r+h) ≤ c*h → 2*u ≤ Y R →
      δ ≤ meshGrid p (meshWidth j) (meshSize j) u (fun y => Y (l+y) - Y l) -
        meshGrid p (meshWidth j) (meshSize j) u (fun y => Y (r+y) - Y r) := by
  obtain ⟨d,hd,hd1,hpow⟩ := mesh_shift_power hp hp1 hR
  have hR0 := zero_lt_one.trans_le hR
  let c := u*d/(8*R)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro h hh hh1
  have he : R * (c*h/u) = d*h/8 := by unfold c; field_simp
  have hc' : c*h ≤ u/2 := by
    have hs : c*h/u ≤ 1/2 := (le_mul_of_one_le_left (by positivity) hR).trans
      (he.trans_le (by linarith only [(mul_le_of_le_one_left hh.le hd1).trans hh1]))
    linarith only [(div_le_iff₀ hu).mp hs]
  refine ⟨d*h/8,by positivity,?_⟩
  have htop : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [meshWidth_tendsto.eventually_le_const (half_pos (mul_pos hd hh)),
    htop.eventually_ge_atTop R] with j hw' hm
  have hw := meshWidth_pos j
  obtain ⟨q,hq,hq'⟩ := shift_width_floor (mul_pos hd hh).le hw
  obtain ⟨L,hL,hL'⟩ := shift_width_floor hR0.le hw
  have hl : (L:ℝ) * meshWidth j * (c*h/u) ≤ d*h/8 :=
    (mul_le_mul_of_nonneg_right hL (by positivity)).trans_eq he
  intro Y l r hY hY0 hl0 hlr hsmall hlarge
  refine le_trans ?_ (shift_grid_row hp hp1 hu hR hh hh1 hd1 (mul_pos hc hh).le hc' hw
    hq hL hL' (hm.trans_eq (meshSize_mul_width j).symm)
    (fun y hy hyR => hpow y h hy hyR hh.le hh1) Y l r hY hY0 hl0 hlr hsmall hlarge)
  linarith only [hl,hw',hq']

end ParticleReview.Shrinking
