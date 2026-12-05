import SlabHeat3D.FrameReflections
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

def continuousOdd (a : C(PacketPoint,ℂ)) : C(PacketPoint,ℂ) :=
  ⟨oddSymbol a,odd_symbol_cont a.continuous⟩

theorem odd_class_eq (a : C(PacketPoint,ℂ)) :
    symbolClass (continuousOdd a)=oddClass (symbolClass a) := by
  have e : continuousOdd a=(1/2:ℂ) • (a-reflectedSymbol a) := by
    ext x : 1
    change (a x-a (reflectWave x))/2=1/2*(a x-a (reflectWave x))
    ring
  rw [e,map_smul,map_sub,oddClass,mirror_class_eq]

theorem odd_class_bound (a : C(PacketPoint,ℂ)) :
    ‖symbolClass (continuousOdd a)‖≤‖symbolClass a‖ := by
  rw [odd_class_eq,oddClass,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  linarith only [mirrorClass.norm_map (symbolClass a),
    norm_sub_le (symbolClass a) (mirrorClass (symbolClass a))]

theorem odd_packet_linear (u : N → ℂ) (f h : C(PacketPoint,ℂ)) (c : ℂ) (i j : J) :
    packetHessian u (oddSymbol (c • f+h : C(PacketPoint,ℂ))) i j=
      c*packetHessian u (oddSymbol f) i j+packetHessian u (oddSymbol h) i j := by
  have e : oddSymbol (c • f+h : C(PacketPoint,ℂ))=(fun x => c*oddSymbol f x+oddSymbol h x) := by
    funext x
    simp only [oddSymbol,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  rw [e]
  exact packet_hessian_linear _ (odd_symbol_cont f.continuous) (odd_symbol_cont h.continuous) _ _ _

theorem odd_packet_zero (u : N → ℂ) (i j : J) :
    packetHessian u (oddSymbol (0 : C(PacketPoint,ℂ))) i j=0 := by
  have h := odd_packet_linear u 0 0 1 i j
  simp only [one_smul,add_zero,one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

end
end SlabHeat3D
