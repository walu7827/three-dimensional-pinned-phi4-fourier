import SlabHeat3D.PhysicalEnvelope
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

/-- Angular frequency of the left endpoint of a transverse frame cell. -/
def gridAngle (p : ZMod M) : WaveCircle := unitAngle ((p.val:ℝ)/M)

theorem grid_character (p : ZMod M) (h : ℤ) :
    ZMod.stdAddChar (p*(h:ZMod M))=fourier h (gridAngle p) := by
  rw [mul_comm,←zsmul_eq_mul,ZMod.stdAddChar_apply,AddChar.map_zsmul_eq_zpow,
    Circle.coe_zpow,ZMod.toCircle_apply,←Complex.exp_int_mul,gridAngle,unitAngle,fourier_coe_apply]
  congr 1
  push_cast
  have a : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have m : (M:ℂ)≠0 := by exact_mod_cast NeZero.ne M
  field_simp

theorem transverse_translation (p a : Face M) (j l : ℤ) :
    transverseWave p (a+((j:ZMod M),(l:ZMod M)))=
      (fourier j (gridAngle p.1)*fourier l (gridAngle p.2))*transverseWave p a := by
  rw [transverseWave,neg_add_rev,face_character_add,transverseWave,←mul_div_assoc,
    ←grid_character,←grid_character,←AddChar.map_add_eq_mul]
  congr 2
  unfold faceCharacter
  simp only [Prod.fst_neg,Prod.snd_neg]
  congr 1
  ring

end
end SlabHeat3D
