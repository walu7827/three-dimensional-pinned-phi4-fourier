import SlabHeat3D.OrderedDecay
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set

def graphRecord (f : ℝ → ℝ) (T : ℝ) := ∫ u in Ioo 0 T, (1-u/T)*f u

def graphAverage (f : ℝ → ℝ) (z a b : ℝ) :=
  ∫ y in a..b, middleWeight y*graphRecord f (y/z)

theorem graph_record_integrable {f : ℝ → ℝ} (c : Continuous f) (T : ℝ) :
    IntegrableOn (fun u => (1-u/T)*f u) (Ioo 0 T) := by
  have k : Continuous (fun u => (1-u/T)*f u) := by fun_prop
  exact (k.integrableOn_Icc (a := 0) (b := T)).mono_set Ioo_subset_Icc_self

theorem graph_record_primitive {f : ℝ → ℝ} (c : Continuous f) {T : ℝ} (h : 0<T) :
    graphRecord f T=(∫ u in (0:ℝ)..T, f u)-(∫ u in (0:ℝ)..T, u*f u)/T := by
  have b : Continuous (fun u => u*f u) := continuous_id.mul c
  rw [graphRecord,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le h.le]
  have e (u : ℝ) : (1-u/T)*f u=f u-u*f u/T := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _)
    ((b.div_const T).intervalIntegrable _ _),intervalIntegral.integral_div]

theorem graph_record_continuous {f : ℝ → ℝ} (c : Continuous f) :
    ContinuousOn (graphRecord f) (Ioi 0) := by
  have b : Continuous (fun u => u*f u) := continuous_id.mul c
  have i : Continuous (fun T => ∫ u in (0:ℝ)..T, f u) :=
    intervalIntegral.continuous_primitive c.intervalIntegrable 0
  have j : Continuous (fun T => ∫ u in (0:ℝ)..T, u*f u) :=
    intervalIntegral.continuous_primitive b.intervalIntegrable 0
  apply (i.continuousOn.sub (j.continuousOn.div continuous_id.continuousOn
    (fun _ ht => ne_of_gt ht))).congr
  exact fun _ h => graph_record_primitive c h

theorem graph_average_integrable {f : ℝ → ℝ} (c : Continuous f)
    {a b z : ℝ} (ha : 0<a) (hab : a≤b) (hz : 0<z) :
    IntervalIntegrable (fun y => middleWeight y*graphRecord f (y/z)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have m : Continuous middleWeight := by unfold middleWeight; fun_prop
  exact m.continuousOn.mul ((graph_record_continuous c).comp (continuous_id.div_const z).continuousOn
    (fun _ h => div_pos (ha.trans_le h.1) hz))

theorem graph_average_sub {f g : ℝ → ℝ} (c : Continuous f) (d : Continuous g)
    {a b z : ℝ} (ha : 0<a) (hab : a≤b) (hz : 0<z) :
    graphAverage f z a b-graphAverage g z a b=graphAverage (fun u => f u-g u) z a b := by
  have e (T : ℝ) : graphRecord (fun u => f u-g u) T=graphRecord f T-graphRecord g T := by
    unfold graphRecord
    simp_rw [mul_sub]
    exact integral_sub (graph_record_integrable c T) (graph_record_integrable d T)
  unfold graphAverage
  simp_rw [e,mul_sub]
  exact (intervalIntegral.integral_sub (graph_average_integrable c ha hab hz)
    (graph_average_integrable d ha hab hz)).symm


end
end SlabHeat3D
