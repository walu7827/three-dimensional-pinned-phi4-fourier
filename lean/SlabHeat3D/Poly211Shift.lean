import SlabHeat3D.Polar206Grid
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix Bool Bool ℂ

def transverse211 (b : Bool) : I := if b then (0,0,1) else (0,1,0)

def cosine211 (b : Bool) (k : SlabWave) :=
  (fourier 1 (if b then k.2.2 else k.2.1)).re

def move211 (h : I) (i : J) := energyIndex (packetMomentum i) (packetSite i+h)

/-- Average the forward and backward transverse translations on
both energy components. Coincident sites on small tori retain both terms. -/
def shift211 (b : Bool) : G := Matrix.of fun i j =>
  ((if move211 (transverse211 b) i=j then 1 else 0)+
    (if move211 (-transverse211 b) i=j then 1 else 0))/2

private theorem shift_vec211 (b : Bool) (v : J → ℂ) (i : J) :
    (complexStiffness (shift211 b) *ᵥ v) i=
      (v (move211 (transverse211 b) i)+v (move211 (-transverse211 b) i))/2 := by
  change (∑ j,((shift211 b i j:ℝ):ℂ)*v j)=_
  simp only [shift211,of_apply,
    Complex.ofReal_div,Complex.ofReal_add,apply_ite Complex.ofReal,Complex.ofReal_zero,
    Complex.ofReal_one,Complex.ofReal_ofNat,div_mul_eq_mul_div,add_mul,←sum_div,
    sum_add_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq,Finset.mem_univ,if_true]

private theorem char211 (b : Bool) (k : SlabGrid n M) :
    (slabChar k (-transverse211 b)+slabChar k (transverse211 b))/2=
      (cosine211 b (gridPoint 0 k).2:ℂ) := by
  let x := if b then gridAngle k.2.2 else gridAngle k.2.1
  have h : slabChar k (-transverse211 b)=fourier 1 x := by
    cases b <;> simp only [x,Bool.false_eq_true,if_false,if_true,←grid_character] <;>
      simp [transverse211,slabChar,faceCharacter]
  rw [show slabChar k (transverse211 b)=conj (slabChar k (-transverse211 b)) by
    rw [slab_char_conj,neg_neg],h,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  change 2*(fourier 1 x).re/2=((fourier 1 x).re:ℂ)
  ring

theorem shift_action211 (b : Bool) :
    BareGridAction 0 (complexStiffness (shift211 b : G))
      (fun z => (cosine211 b z.2:ℂ) • (1:Mat)) := by
  intro v k i
  have e (h : I) (x : I) : move211 h (energyIndex i x)=energyIndex i (x+h) := by
    simp only [move211,(energy_index_read _ _).1,(energy_index_read _ _).2]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,sum_ite_eq,Finset.mem_univ,if_true]
  rw [←char211]
  unfold gridPair
  have t := grid_transform_shift (fun x => v (energyIndex i x)) k (-transverse211 b)
  rw [neg_neg] at t
  rw [div_mul_eq_mul_div,add_mul,←grid_transform_shift,←t]
  simp only [gridTransform,shift_vec211,e,mul_div_assoc',mul_add,←sum_div,sum_add_distrib]

end
end SlabHeat3D.EulerSum
