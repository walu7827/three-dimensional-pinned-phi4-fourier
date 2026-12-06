import SlabHeat3D.Inner148Graph
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

open Matrix
local notation "Rows" => S → J → ℂ

theorem innerGraph148_odd {Y : Rows}
    (h : ∀ l b,Y (mirrorSite l) (packetMirror b)= -Y l b) (x : Ph) :
    (innerGraph148 (physicalRow148 U Y)).test U (slabReflection x)=
      -(innerGraph148 (physicalRow148 U Y)).test U x := by
  have g := chart152_mirror U (energy_root_mirror p zero_le_one a s)
  have f (l : S) (b : J) : physicalRow148 U Y (mirrorSite l) (packetMirror b)=
      -physicalRow148 U Y l b := by
    rw [physicalRow148,physicalRow148,vecMul,vecMul,dotProduct,dotProduct,
      ←packetMirror.sum_comp,←sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [h,neg_mul]
    exact congrArg (fun z => -(Y l c*z)) (congrFun (congrFun g c) b)
  have q (l : S) (b : J) : pos44 (mirrorSite l) (packetMirror b)=pos44 l b := by
    change (if packetMirror (.inl l)=packetMirror b then (1:ℂ) else 0)=_
    simp [pos44]
  refine odd44_test p a s ?_ x
  intro b
  rw [innerGraph148_tensor,innerGraph148_tensor,←mirrorSite.sum_comp,←sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  change pos44 (mirrorSite l) (packetMirror (b 0))*pos44 (mirrorSite l) (packetMirror (b 1))*
    pos44 (mirrorSite l) (packetMirror (b 2))*physicalRow148 U Y (mirrorSite l) (packetMirror (b 3))=_
  rw [q,q,q,f,mul_neg]

end
end SlabHeat3D.EulerSum
