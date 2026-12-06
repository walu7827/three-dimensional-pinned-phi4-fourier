import SlabHeat3D.ZeroCollisionVector
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

abbrev SlabTimeSpace (T : ℝ) :=
  Lp (Lp ℂ 2 (cellLaw.prod waveLaw)) 2 (volume.restrict (Ioc 0 T))

/-- The dX dk bilinear pairing integrated over the kinetic time window,
on the ambient space before restricting to the R13 symmetries. -/
def slabTimePair {T : ℝ} (f y : SlabTimeSpace T) :=
  ∫ t in Ioc 0 T,responsePair (f t) (y t)

theorem slab_time_pair_integrable {T : ℝ} (f y : SlabTimeSpace T) :
    IntegrableOn (fun t => responsePair (f t) (y t)) (Ioc 0 T) :=
  ((Lp.memLp f).norm.integrable_mul (Lp.memLp y).norm).mono'
    (response_pair_cont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable f).prodMk (Lp.aestronglyMeasurable y)))
    (ae_of_all _ fun t => response_pair_bound (f t) (y t))

theorem slab_time_mem (T : ℝ) {h : ℝ → H} (c : ContinuousOn h (Ici 0)) :
    MemLp h 2 (volume.restrict (Ioc 0 T)) := by
  have v : Continuous (fun t => h (max t 0)) :=
    c.comp_continuous (continuous_id'.max continuous_const)
      (fun t => show (0:ℝ)≤max t 0 from le_max_right _ _)
  have m : MemLp (fun t => h (max t 0)) 2 (volume.restrict (Ioc 0 T)) :=
    (memLp_two_iff_integrable_sq_norm v.aestronglyMeasurable).mpr
      ((v.norm.pow 2).integrableOn_Ioc)
  apply m.ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [max_eq_left ht.1.le]

theorem slab_product_mem (T : ℝ) {ψ : ℝ → ℂ} (c : Continuous ψ) (f : C(PacketPoint,ℂ)) :
    MemLp (fun t => ψ t • (response_test_mem f).toLp _) 2 (volume.restrict (Ioc 0 T)) :=
  slab_time_mem T (c.smul continuous_const).continuousOn

theorem response_pair_smul (z : ℂ) (f y : H) :
    responsePair (z • f) y=z*responsePair f y := by
  unfold responsePair
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul z f] with x e
  rw [e,Pi.smul_apply,smul_eq_mul,mul_assoc]

end
end SlabHeat3D
