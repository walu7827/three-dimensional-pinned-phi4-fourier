import SlabHeat3D.BareEndpointProjection
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Ph" => Phase n M
local notation "Sq" => Matrix J J ℂ
local notation "TG" => Function.HasTemperateGrowth
local notation "unitRow" => (fun b : J => (Pi.single b 1 : J → ℝ))
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "ρ" => referenceGibbs W
local notation "D" => decodeEnergy W⁻¹
local notation "U" => bareRoot ν n M
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))

/-- A single finite Fourier coefficient, with the displacement pointing
from the left site to the right site. -/
def bareGridLine (X : ℝ) (g : PacketPoint → ℂ) (z : I) :=
  (∑ k : SlabGrid n M,slabChar k z*g (gridPoint X k))/(slabVolume n M:ℂ)

theorem bare_dual_sum (k l : SlabGrid n M) :
    (∑ x : I,slabChar k x*slabChar l (-x))=
      if k=l then (slabVolume n M:ℂ) else 0 := by
  let e : I ≃ SlabGrid n M := Equiv.prodCongr (ZMod.finEquiv (n+1)).toEquiv (Equiv.refl _)
  have h (x : I) : slabChar k x*slabChar l (-x)=slabChar (e x) (e.symm k+ -(e.symm l)) := by
    rw [slab_char_add]
    simp [e,slabChar,faceCharacter,mul_comm]
  simp_rw [h]
  rw [Equiv.sum_comp e (fun a => slabChar a (e.symm k+ -(e.symm l))),slab_char_sum]
  simp [←sub_eq_add_neg,sub_eq_zero]

/-- Transform the column variable of one row. The minus sign in the
wave number is essential for the bilinear pairing without conjugation. -/
theorem bare_line_transform (X : ℝ) (g : PacketPoint → ℂ) (x : I) (k : SlabGrid n M) :
    gridTransform (fun y => bareGridLine X g (-x+y)) k=
      slabChar k x*g (gridPoint X (-k)) := by
  have v : (slabVolume n M:ℂ)≠0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'
  unfold gridTransform bareGridLine
  simp only [←mul_div_assoc,←sum_div,mul_sum]
  rw [sum_comm,div_eq_iff v]
  have a (l : SlabGrid n M) :
      (∑ y : I,slabChar k y*(slabChar l (-x+y)*g (gridPoint X l)))=
        (if k= -l then (slabVolume n M:ℂ) else 0)*(slabChar l (-x)*g (gridPoint X l)) := by
    rw [←bare_dual_sum,sum_mul]
    apply sum_congr rfl
    intro y _
    rw [bare_char_reverse,neg_neg,slab_char_add]
    ring
  simp_rw [a,show ∀ l : SlabGrid n M,(k= -l)=(l= -k) from fun l => propext
    (by constructor <;> intro h <;> rw [h,neg_neg]),ite_mul,zero_mul]
  rw [sum_ite_eq',if_pos (Finset.mem_univ _),bare_char_reverse,neg_neg]
  ring

def BareGridAction (X : ℝ) (A : Sq) (F : PacketPoint → Matrix Bool Bool ℂ) : Prop :=
  ∀ (v : J → ℂ) (k : SlabGrid n M) (i : Bool),
    gridPair (A *ᵥ v) k i=∑ j,F (gridPoint X k) i j*gridPair v k j

theorem bare_action_mul {X : ℝ} {A B : Sq} {F G : PacketPoint → Matrix Bool Bool ℂ}
    (a : BareGridAction X A F) (b : BareGridAction X B G) :
    BareGridAction X (A*B) (fun z => F z*G z) := by
  intro v k i
  rw [←mulVec_mulVec,a]
  simp only [b _ _ _,Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem bare_action_entry {X : ℝ} {A : Sq} {F : PacketPoint → Matrix Bool Bool ℂ}
    (a : BareGridAction X A F) (i j : Bool) (x y : I) :
    A (energyIndex i x) (energyIndex j y)=bareGridLine X (fun z => F z i j) (-x+y) := by
  have v : (slabVolume n M:ℂ)≠0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'
  have u (k : SlabGrid n M) :
      gridPair (A.col (energyIndex j y)) k i=F (gridPoint X k) i j*slabChar k y := by
    rw [←mulVec_single_one,a]
    simp [bare_grid_single,(energy_index_read _ _).1,(energy_index_read _ _).2,mul_ite]
  have e := bare_grid_inversion (fun l => A (energyIndex i l) (energyIndex j y)) x
  rw [bareGridLine,eq_div_iff v,mul_comm,←e]
  apply sum_congr rfl
  intro k _
  change slabChar k (-x)*gridPair (A.col (energyIndex j y)) k i=_
  rw [u,slab_char_add]
  ring

end
end SlabHeat3D
