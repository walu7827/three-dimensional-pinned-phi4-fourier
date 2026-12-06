import SlabHeat3D.Loss208Regular
import SlabHeat3D.BareCollisionLeg
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
local notation "ρ" => (regularResonance ν p : Measure FreeWaves)
variable {f : SlabWave → ℂ}

open private cycle cycle_measure from SlabHeat3D.ResonantLegCycle

def square208 (ν : ℝ) (f : SlabWave → ℂ) (i : Fin 4) (k : FreeWaves) :=
  bareCollisionWeight ν i k ^ 2 * f (collisionWaves k i)

include p in
theorem square_cont208 (c : Continuous f) (i : Fin 4) :
    Continuous (square208 ν f i) :=
  ((bare_weight_cont p i).pow 2).mul (c.comp (collision_leg_cont i))

private theorem cycle_den (ν : ℝ) (k : FreeWaves) :
    (∏ i,(bareFrequency ν (0,collisionWaves (cycle k) i):ℂ))=
    ∏ i,(bareFrequency ν (0,collisionWaves k i):ℂ) := by
  simp only [Fin.prod_univ_four,collisionWaves,cycle]
  simp
  rw [show k.2.2+(k.1+(k.2.1-k.2.2))-k.2.1=k.1 by abel,←add_sub_assoc]
  ring

private theorem cycle_square (ν : ℝ) (f : SlabWave → ℂ) (i j : Fin 4)
    (e : ∀ k,collisionWaves (cycle k) i=collisionWaves k j) (k : FreeWaves) :
    square208 ν f i (cycle k)=square208 ν f j k := by
  simp only [square208,bareCollisionWeight,cycle_den,e,div_pow,mul_pow]
  have h (s : Bool) : (waveSign s:ℂ)^2=1 := by cases s <;> norm_num [waveSign]
  rw [h,h]

include p in
theorem same_square208 (c : Continuous f) (i : Fin 4) :
    (∫ k,square208 ν f i k ∂ρ)=∫ k,square208 ν f 0 k ∂ρ := by
  let M := fun j => ∫ k,square208 ν f j k ∂ρ
  have t (j l : Fin 4) (e : ∀ k,collisionWaves (cycle k) j=collisionWaves k l) : M l=M j := by
    refine tendsto_nhds_unique (regular_test208 p (square_cont208 p c l))
      ((regular_test208 p (square_cont208 p c j)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have a := cycle_measure ν (show 0<u from hu)
    have b := integral_map (μ:=resonanceMeasure ν u) a.measurable.aemeasurable
      (square_cont208 p c j).aestronglyMeasurable
    rw [a.map_eq] at b
    simp_rw [cycle_square ν f j l e] at b
    exact b
  have x : M 2=M 0 := t 0 2 (fun _ => rfl)
  have y : M 1=M 0 := (t 2 1 (fun _ => rfl)).trans x
  have z : M 3=M 0 := (t 1 3 (fun k => add_sub_assoc _ _ _ |>.symm)).trans y
  change M i=M 0
  fin_cases i
  · rfl
  · exact y
  · exact x
  · exact z

end
end SlabHeat3D.EulerSum
