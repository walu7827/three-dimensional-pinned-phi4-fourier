import SlabHeat3D.Loss208Signs
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate

open private shift_law from SlabHeat3D.ResonantLegCycle

private def swapLast (k : FreeWaves) : FreeWaves := (k.1,k.2.1,lastWave k)

private theorem last_twice (k : FreeWaves) : lastWave (swapLast k)=k.2.2 := by
  simp only [swapLast,lastWave]
  abel

private theorem last_law : MeasurePreserving swapLast freeLaw freeLaw := by
  have a := measurePreserving_prodAssoc waveLaw waveLaw waveLaw
  let g := fun (z : SlabWave × SlabWave) (w : SlabWave) => -(w+(z.1+z.2))
  have m : Measurable (Function.uncurry g) := by unfold g Function.uncurry; fun_prop
  have t := (MeasurePreserving.id (waveLaw.prod waveLaw)).skew_product (g:=g)
    (μc:=waveLaw) (μd:=waveLaw) m
    (Eventually.of_forall fun z => (reverse_wave_law.comp (shift_law (z.1+z.2))).map_eq)
  have e : swapLast=fun k => (k.1,k.2.1,g (k.1,k.2.1) k.2.2) := by
    funext k
    simp only [swapLast,lastWave,g]
    rw [add_comm k.2.2,add_assoc]
  rw [e]
  exact a.comp (t.comp (MeasurePreserving.symm _ a))

/-- Both swaps fix the tested outer momentum. -/
theorem three_equal208 (ν u : ℝ) (f : SlabWave → ℂ) :
    width208 ν f u (false,true,false)=width208 ν f u (true,false,false) ∧
    width208 ν f u (false,false,true)=width208 ν f u (true,false,false) := by
  let T := fun k : FreeWaves => (k.1,k.2.2,k.2.1)
  have m : MeasurePreserving T freeLaw freeLaw :=
    (MeasurePreserving.id waveLaw).prod Measure.measurePreserving_swap
  have e : width208 ν f u (false,true,false)=width208 ν f u (true,false,false) := by
    unfold width208
    rw [←bare_free_change T (fun _ => rfl) m]
    apply integral_congr_ae
    filter_upwards with k
    simp [weight208,wavePhase,Fin.sum_univ_four,signs208,closedWaves,waveSign,T,lastWave,
      add_comm,add_left_comm,add_assoc,mul_comm]
  refine ⟨e,Eq.trans ?_ e⟩
  have t : Function.Involutive swapLast := fun k => Prod.ext rfl (Prod.ext rfl (last_twice k))
  unfold width208
  rw [←bare_free_change swapLast t last_law]
  apply integral_congr_ae
  filter_upwards with k
  simp [weight208,wavePhase,Fin.sum_univ_four,signs208,closedWaves,waveSign,last_twice]
  simp only [swapLast]
  ring_nf

end
end SlabHeat3D.EulerSum
