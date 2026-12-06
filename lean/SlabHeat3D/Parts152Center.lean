import SlabHeat3D.Parts152Odd
import SlabHeat3D.TrueForceMirror
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

local notation "G" => gibbs n M ν 1 ε

theorem hessian152_mirror (X : Mat) (i j : J) :
    hessian152 U (odd152 X) (packetMirror i) (packetMirror j)=
      -hessian152 U (odd152 X) i j := by
  let R := complexChart U⁻¹
  have r (b c) : R (packetMirror b) (packetMirror c)=R b c :=
    congrFun (congrFun (inverse152_mirror (n:=n) (M:=M) p a s) b) c
  have t (b c) : odd152 X (packetMirror b) (packetMirror c)= -odd152 X b c :=
    packet_odd_mirror X b c
  unfold hessian152
  rw [Matrix.mul_apply,Matrix.mul_apply,←packetMirror.sum_comp,←sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply,Matrix.mul_apply,←packetMirror.sum_comp]
  change (∑ c,R (packetMirror c) (packetMirror i)*
    (odd152 X (packetMirror c) (packetMirror b)+odd152 X (packetMirror b) (packetMirror c)))*
    R (packetMirror b) (packetMirror j)=
    -((∑ c,R c i*(odd152 X c b+odd152 X b c))*R b j)
  simp only [r,t,←neg_add,mul_neg,sum_neg_distrib,neg_mul]

/-- In the mirror odd quadratic the change of centering vanishes
identically, also before pairing against the temperature source. -/
theorem center152 (X : Mat) :
    wick152 U (odd152 X)=energyAppellTensor U G (halfSlots (hessian152 U (odd152 X))) := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  let D := hessian152 U (odd152 X)
  let m := fun i j => ∫ x,energyChart U x i*energyChart U x j ∂G
  have b (i j) : m (packetMirror i) (packetMirror j)=m i j := by
    have c (k) : Continuous (fun x => energyChart U x k) := (energyLeg U k).continuous
    have h := (true_slab_reflection (n:=n) (M:=M) ν ε).hasLaw.integral_comp
      ((c i).mul (c j)).aestronglyMeasurable
    change (∫ x,energyChart U (slabReflection x) i*energyChart U (slabReflection x) j ∂G)=m i j at h
    simp only [energy_chart_mirror p zero_le_one a s,Function.comp_apply] at h
    exact h
  let f := fun i j => ((m i j-(if i=j then 1 else 0):ℝ):ℂ)*((1/2:ℂ)*D i j)
  have z : (∑ i,∑ j,f i j)=0 := by
    have t (i j) : f (packetMirror i) (packetMirror j)= -f i j := by
      simp only [f,D,b,hessian152_mirror p a s,packetMirror.injective.eq_iff,mul_neg]
    have r : (∑ i,∑ j,f i j)= -(∑ i,∑ j,f i j) := by
      rw [←sum_neg_distrib,←packetMirror.sum_comp (fun i => ∑ j,f i j)]
      refine sum_congr rfl fun i _ => ?_
      rw [←packetMirror.sum_comp (fun j => f (packetMirror i) j)]
      simp only [t,sum_neg_distrib]
    linear_combination r/2
  funext x
  apply sub_eq_zero.mp
  refine Eq.trans ?_ z
  change energyAppellTensor U (referenceGibbs U) (halfSlots D) x-
    energyAppellTensor U G (halfSlots D) x=_
  rw [energyAppellTensor,energyAppellTensor,←sum_sub_distrib,
    ←Equiv.sum_comp (finTwoArrowEquiv J).symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [harmonic_two_chart p zero_le_one a s,energyAppell,
    two_label_centered _ _ (fun k => return_chart_zero U ν ε _),←sub_mul,
    ←Complex.ofReal_sub]
  change (((energyChart U x i*energyChart U x j-(if i=j then 1 else 0))-
    (energyChart U x i*energyChart U x j-m i j):ℝ):ℂ)*((1/2:ℂ)*D i j)=f i j
  unfold f
  rw [sub_sub_sub_cancel_left]

end
end SlabHeat3D.EulerSum
