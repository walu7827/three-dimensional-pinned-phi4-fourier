import SlabHeat3D.PacketExtension
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

private theorem class_star_cont : Continuous (star : SymbolSpace → SymbolSpace) := by
  apply Isometry.continuous
  rw [isometry_iff_dist_eq]
  intro a b
  rw [dist_eq_norm_sub,dist_eq_norm_sub,Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
  filter_upwards [Lp.coeFn_sub (star a) (star b),Lp.coeFn_sub a b,Lp.coeFn_star a,Lp.coeFn_star b]
    with q e f u v
  rw [e,f,Pi.sub_apply,Pi.sub_apply,u,v]
  change ‖star (a q)-star (b q)‖=_
  rw [←star_sub,norm_star]

private theorem symbol_class_star (f : C(PacketPoint,ℂ)) :
    star (symbolClass f)=symbolClass (star f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (symbolClass f),symbol_class_ae f,symbol_class_ae (star f)]
    with q e u v
  rw [e,v,Pi.star_apply,u]
  rfl

/-- The real-preserving convention of R12 survives completion.
The extended test remains complex linear. -/
theorem packet_L2_conjugate {u : N → ℂ} (hu : cMass u=1) (a : SymbolSpace) (i j : J) :
    packetHessianL2 u (star a) i j=conj (packetHessianL2 u a i j) := by
  have h : Continuous (fun b => packetHessianL2 u b i j) :=
    (PiLp.continuous_apply 2 (fun _ : J × J => ℂ) (i,j)).comp (packetMapL2 u).continuous
  refine symbol_class_dense.induction_on (p:=fun b =>
    packetHessianL2 u (star b) i j=conj (packetHessianL2 u b i j)) a
    (isClosed_eq (h.comp class_star_cont) (continuous_star.comp h)) ?_
  intro f
  have e : oddSymbol (star f : C(PacketPoint,ℂ))=(fun x => conj (oddSymbol f x)) := by
    funext x
    simp [oddSymbol,map_ofNat]
  rw [symbol_class_star,packet_L2_continuous_input hu,packet_L2_continuous_input hu,e,
    packet_hessian_conjugate]

end
end SlabHeat3D
