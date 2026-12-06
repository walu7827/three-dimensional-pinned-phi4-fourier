import SlabHeat3D.RowCharacter
import SlabHeat3D.FaceFourierRecovery
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
abbrev SlabGrid (n M : ℕ) := ZMod (n+1) × Face M

def gridPoint (X : ℝ) (k : SlabGrid n M) : PacketPoint :=
  (X,gridAngle k.1,gridAngle k.2.1,gridAngle k.2.2)

def slabChar (k : SlabGrid n M) (x : Site n M) :=
  ZMod.stdAddChar (-(k.1*ZMod.finEquiv (n+1) x.1))*faceCharacter k.2 x.2

theorem slab_char_add (k : SlabGrid n M) (x y : Site n M) :
    slabChar k (x+y)=slabChar k x*slabChar k y := by
  simp only [slabChar,Prod.fst_add,Prod.snd_add,map_add,mul_add,neg_add,
    AddChar.map_add_eq_mul,face_character_add]
  ring

private theorem std_neg {d : ℕ} [NeZero d] (x : ZMod d) :
    conj (ZMod.stdAddChar x)=ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

theorem slab_char_conj (k : SlabGrid n M) (x : Site n M) :
    conj (slabChar k x)=slabChar k (-x) := by
  simp [slabChar,faceCharacter,std_neg,add_comm]

theorem slab_char_step (k : SlabGrid n M) (t : SlabMode) :
    slabChar k (-(modeStep t n M))=
      fourier t.normal (gridAngle k.1)*modePhase t (gridAngle k.2.1) (gridAngle k.2.2) := by
  rw [modePhase,←grid_character,←grid_character,←grid_character]
  simp [slabChar,modeStep,faceCharacter,AddChar.map_add_eq_mul,mul_comm]

private theorem normal_sum (r : N) :
    (∑ k : ZMod (n+1),ZMod.stdAddChar (-(k*ZMod.finEquiv (n+1) r)))=
      if r=0 then ((n:ℂ)+1) else 0 := by
  by_cases h : r=0
  · simp [h,ZMod.card]
  rw [if_neg h]
  have hn : ZMod.finEquiv (n+1) r≠0 := (map_ne_zero_iff _ (ZMod.finEquiv _).injective).mpr h
  simp_rw [mul_comm _ (ZMod.finEquiv (n+1) r),←neg_mul]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ (neg_ne_zero.mpr hn))

theorem slab_char_sum (x : Site n M) :
    (∑ k : SlabGrid n M,slabChar k x)=if x=0 then (slabVolume n M:ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [slabChar,←mul_sum,←sum_mul,normal_sum,face_character_orthogonality]
  rcases x with ⟨r,y⟩
  by_cases h : r=0 <;> by_cases g : y=0 <;> simp [h,g,Prod.ext_iff,slabVolume,area]

end
end SlabHeat3D
