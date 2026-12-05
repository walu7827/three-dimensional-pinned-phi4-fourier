import SlabHeat3D.BarePositionRow
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => bareRoot ν n M
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))

theorem bare_grid_self_zero (ν : ℝ) (f : PacketPoint → ℂ) (X : ℝ) :
    (∑ k : SlabGrid n M,raySelfPair ν f (gridPoint X k))=0 := by
  have e (k : SlabGrid n M) :
      raySelfPair ν f (gridPoint X ((Equiv.neg (SlabGrid n M)) k))=
        -raySelfPair ν f (gridPoint X k) := by
    change raySelfPair ν f (gridPoint X (-k))=_
    rw [bare_grid_reverse,ray_self_reverse]
  have h := Equiv.sum_comp (Equiv.neg (SlabGrid n M)) (fun k => raySelfPair ν f (gridPoint X k))
  simp_rw [e,sum_neg_distrib] at h
  exact neg_eq_self.mp h

theorem bare_position_character (hν : 0<ν) (i : I) (k : SlabGrid n M) (X : ℝ) :
    (∑ j,slabChar k (-i+j)*(U⁻¹ i j:ℂ))=(bareFrequency ν (gridPoint X k):ℂ)⁻¹ := by
  have e := congrFun (bare_inverse_character hν k) i
  change (∑ j,(U⁻¹ i j:ℂ)*slabChar k j)=(bareFrequency ν (gridPoint 0 k):ℂ)⁻¹*slabChar k i at e
  have w : bareFrequency ν (gridPoint X k)=bareFrequency ν (gridPoint 0 k) := rfl
  simp_rw [slab_char_add,mul_assoc,←mul_sum]
  rw [sum_congr rfl (fun j _ => mul_comm (slabChar k j) _),e,w,mul_left_comm,
    ←slab_char_add,neg_add_cancel]
  simp [slabChar,faceCharacter]

/-- R9 §3. The internal pair is exactly the zero displacement of
the mixed symbol on the same finite grid, including self-inverse waves. -/
theorem bare_internal_grid (hν : 0<ν) (f : PacketPoint → ℂ) (X : ℝ) (i : I) :
    (∑ b : J,bareBranchBoard f X (.inr i) b*(aRow i b:ℂ))=
      (∑ k : SlabGrid n M,raySelfPair ν f (gridPoint X k))/(slabVolume n M:ℂ) := by
  rw [Fintype.sum_sum_type]
  simp only [bare_position_entry,chartEntry,Complex.ofReal_zero,mul_zero,sum_const_zero,add_zero]
  change (∑ j : I,((∑ k : SlabGrid n M,slabChar k (-i+j)*
    branchMatrix f (gridPoint X k) true false)/(slabVolume n M:ℂ))*(U⁻¹ i j:ℂ))=_
  simp_rw [div_mul_eq_mul_div,←sum_div,sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [raySelfPair,←bare_position_character hν i k X,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem bare_internal_zero (hν : 0<ν) (f : PacketPoint → ℂ) (X : ℝ) (i : I) :
    (∑ b : J,bareBranchBoard f X (.inr i) b*(aRow i b:ℂ))=0 := by
  rw [bare_internal_grid hν,bare_grid_self_zero,zero_div]

end
end SlabHeat3D
