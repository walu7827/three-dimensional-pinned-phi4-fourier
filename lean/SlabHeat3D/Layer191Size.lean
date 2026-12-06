import SlabHeat3D.Layer191Labels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Vol" => slabVolume n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

variable {k : ℕ}

private theorem perm191_size (x : ComplexSlots J k) (d : Equiv.Perm (Fin k)) :
    layerSize (x ∘ slotPerm d)=layerSize x := by
  exact congrArg (fun r => Real.sqrt r/Real.sqrt Vol)
    ((slotPerm d).sum_comp (fun i => ‖x i‖^2))

theorem rise191_size (x : ComplexSlots J (k+1)) (d : Fin (k+1)) :
    layerSize (rise191 U x d)≤Real.sqrt ((1/ν^2)^3)*layerSize x := by
  let y := x ∘ slotPerm (Equiv.swap 0 d)
  have inv := (physical_energy_root_inverse (n:=n) (M:=M) p zero_le_one a s).2.2
  have b := slot_insert_bound (d:=k) U⁻¹ (show 0≤1/ν^2 by positivity)
    (fun z => by rw [show U⁻¹ᵀ=U⁻¹ from inv]; exact physical_energy_inverse_root_bound p zero_le_one a s z)
  have h : cMass (rawRise U⁻¹ y)≤(1/ν^2)^3*cMass y := by
    rw [c_mass_parts,c_mass_parts,mul_add]
    change legMass (Complex.re ∘ rawRise U⁻¹ y)+legMass (Complex.im ∘ rawRise U⁻¹ y)≤_
    rw [(raw_rise_parts U⁻¹ y).1,(raw_rise_parts U⁻¹ y).2]
    exact add_le_add (b _) (b _)
  have e := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by positivity)] at e
  have t : rise191 U x d=(-1:ℂ) • rawRise U⁻¹ y := by simp [rise191,y]
  rw [t,smul_layer_size,norm_neg,norm_one,one_mul,←perm191_size x (Equiv.swap 0 d),
    layerSize,layerSize,←mul_div_assoc]
  exact div_le_div_of_nonneg_right e (Real.sqrt_nonneg _)

theorem integrated191_size {R C : ℝ} (hr : 0<R) (hc : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 (volume.restrict (Icc 0 R)))
    (x : ComplexSlots J (k+1)) (d : Fin (k+1)) :
    layerSize (layerIntegral U R w (rise191 U x d))≤
      threeCost ν C*timeSize R w*layerSize x := by
  have t : rise191 U x d=(-1:ℂ) • rawRise U⁻¹ (x ∘ slotPerm (Equiv.swap 0 d)) := by
    simp [rise191]
  rw [t,layer_smul U hw,smul_layer_size,norm_neg,norm_one,one_mul]
  exact (raw_rise_size p zero_le_one a s hr hc decay hw _).trans_eq (by rw [perm191_size])

end
end SlabHeat3D.EulerSum
