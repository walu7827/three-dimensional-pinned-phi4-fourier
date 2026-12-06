import SlabHeat3D.Double148Square
import SlabHeat3D.Double148Frame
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

local notation "Edge" => S → S → ℂ
local notation "Rows" => S → J → ℂ

theorem open148_bound (r : Side148) (h : ∀ c, (∑ i,if r i=c then 1 else 0 : ℕ)=3)
    {P D E : Edge} {F G : Rows} {b d : ℝ} (k : 0≤b) (l : 0≤d)
    (p : ReturnFrame P b) (u : ReturnFrame D d) (v : ReturnFrame E d)
    (f : ReturnFrame F b) (g : ReturnFrame G b) :
    size44 (open148 r P D E F G)≤b^3*d^2 := by
  have a := frameOp148 k p
  have x := frameOp148 l u
  have y := frameOp148 l v
  have z (R : Rows) (t : ReturnFrame R b) : ‖energyOp (cross148 R)‖≤b*b :=
    frameOp148 (mul_nonneg k k) (return_frame_join k k t (frameConj148 t))
  let C : Fin 8 → ℝ := ![b,b,d,d,d,d,b*b,b*b]
  have q (e) : ‖energyOp (wire148 P D E F G e)‖≤C e := by
    fin_cases e
    · exact a
    · exact op_conj a
    · exact x
    · exact y
    · exact op_conj x
    · exact op_conj y
    · exact z F f
    · exact z G g
  have w := slab_graph_bound (evenDouble148 r h) (connectedDouble148 r) q
    (w:=fun _ _ => 1) (D:=fun _ => 1) (fun _ _ => le_of_eq norm_one)
  rw [square148,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),abs_of_pos slab_volume_pos,prod_const_one,one_mul] at w
  apply (sq_le_sq₀ (size44_nonneg _) (by positivity)).mp
  rw [size44,mul_pow,inv_pow,Real.sq_sqrt slab_volume_pos.le,inv_mul_eq_div]
  refine w.trans_eq ?_
  norm_num [C,Fin.prod_univ_succ]
  ring

end
end SlabHeat3D.EulerSum
