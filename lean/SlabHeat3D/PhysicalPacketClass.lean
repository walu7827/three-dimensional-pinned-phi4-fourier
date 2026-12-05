import SlabHeat3D.PacketExtension
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

/-- R13 starts with an already odd continuous test. Oddness is required
only on the physical strip, even when the chosen extension outside differs. -/
theorem physical_packet_class {u : N → ℂ} (hu : cMass u=1) (a : C(PacketPoint,ℂ))
    (ha : MirrorOddSymbol a) :
    packetHessianL2 (M:=M) u (symbolClass a)=packetHessian u a := by
  rw [packet_L2_continuous_input hu]
  let d : C(PacketPoint,ℂ) := continuousOdd a-a
  have z : symbolClass d=0 := by
    have v : symbolClass d=symbolClass 0 := by
      apply Lp.ext
      filter_upwards [symbol_class_ae d,symbol_class_ae 0,frame_interior] with q e f h
      rw [e,f]
      change (a (framePoint q)-a (reflectWave (framePoint q)))/2-a (framePoint q)=0
      rw [ha (framePoint q) (Ioo_subset_Icc_self h.1)]
      ring
    rw [v,map_zero]
  have b := packet_hessian_hs (M:=M) hu d.continuous
  rw [←symbol_class_energy,z,norm_zero,zero_pow (by decide : 2≠0),mul_zero,
    div_le_iff₀ slab_volume_pos,zero_mul,←hs_entries_mass] at b
  have e := coeff_zero (x:=hsEntries (packetHessian (M:=M) u d)) (by
    rw [cLength,le_antisymm b (c_mass_nonneg _),Real.sqrt_zero])
  funext i j
  have v : packetHessian u d i j=0 := congrFun e (i,j)
  have h := packet_hessian_linear (M:=M) u a.continuous (continuousOdd a).continuous (-1) i j
  have p : (fun y => (-1:ℂ)*a y+continuousOdd a y)=d := by
    funext y
    change -1*a y+continuousOdd a y=continuousOdd a y-a y
    ring
  rw [p,v] at h
  change packetHessian u (continuousOdd a) i j=_
  linear_combination -h

end
end SlabHeat3D
