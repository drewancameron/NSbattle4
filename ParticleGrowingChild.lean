module

public import ParticleGrowingRow
public import EvidenceCovarianceRegular

/-! # One marginal of the frozen birth law

G2T.3 with the surviving cloud frozen throughout the batch. Only
the parent draw and the attempts in one block are integrated out. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling EvidenceBounds
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n)

private theorem measurable_last {A O U Y : Type*}
    [MeasurableSpace A] [MeasurableSpace O] [MeasurableSpace U] [MeasurableSpace Y]
    (F : A → O → U → Y)
    (hF : Measurable (fun p : (A × O) × U => F p.1.1 p.1.2 p.2)) (X : A) (o : O) :
    Measurable (F X o) :=
  hF.comp (measurable_prodMk_left (x := (X,o)))

private theorem measurable_average {A O U Y Z : Type*}
    [MeasurableSpace A] [MeasurableSpace O] [MeasurableSpace U] [MeasurableSpace Y]
    [MeasurableSpace Z] (P : Measure U) [IsProbabilityMeasure P]
    (F : A → O → U → Y) (hF : Measurable (fun p : (A × O) × U => F p.1.1 p.1.2 p.2))
    {X : Z → A} {o : Z → O} (hX : Measurable X) (ho : Measurable o)
    {f : Y → ℝ} (hf : Measurable f) :
    Measurable (fun a => ∫ u, f (F (X a) (o a) u) ∂P) := by
  have hm : Measurable (fun p : Z × U => f (F (X p.1) (o p.1) p.2)) :=
    hf.comp (hF.comp (((hX.prodMk ho).comp measurable_fst).prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

def childLaw (X : Label n → Point d) (o : OrderCode n) : Measure (Point d) :=
  (blockLaw M k).map (draw S k X o)

theorem measurable_draw_block (X : Label n → Point d) (o : OrderCode n) :
    Measurable (draw S k X o) :=
  measurable_last (draw S k) (measurable_draw S k) X o

instance (X : Label n → Point d) (o : OrderCode n) : IsProbabilityMeasure (childLaw S k X o) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_draw_block S k X o).aemeasurable).mpr inferInstance

def prediction (X : Label n → Point d) (o : OrderCode n) (f : Point d → ℝ) :=
  ∫ y, f y ∂childLaw S k X o

theorem prediction_eq_integral (X : Label n → Point d) (o : OrderCode n)
    {f : Point d → ℝ} (hf : Measurable f) :
    prediction S k X o f = ∫ u, f (draw S k X o u) ∂blockLaw M k :=
  integral_map (measurable_draw_block S k X o).aemeasurable hf.aestronglyMeasurable

theorem abs_prediction_le (X : Label n → Point d) (o : OrderCode n)
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) : |prediction S k X o f| ≤ B :=
  (norm_integral_le_of_norm_le_const (μ := childLaw S k X o) (f := f) (C := B)
    (ae_of_all _ hb)).trans_eq (by simp)

theorem measurable_prediction {A : Type*} [MeasurableSpace A]
    {X : A → Label n → Point d} {o : A → OrderCode n}
    (hX : Measurable X) (ho : Measurable o) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun a => prediction S k (X a) (o a) f) := by
  simp_rw [prediction_eq_integral S k _ _ hf]
  exact measurable_average (blockLaw M k) (draw S k) (measurable_draw S k) hX ho hf

end ParticleReview.Growing
