import SlabHeat3D.WallAmplitude
import SlabHeat3D.TransverseTranslation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

open Matrix
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "hg" => (by norm_num : (0:ℝ)≤1)

/-- Normal field times the normalized transverse plane wave in R6. -/
def flightLift (k : Face M) (q : N → ℂ) (i : Site n M) :=
  q i.1*transverseWave k i.2

private theorem opposite_character (k a : Face M) :
    faceCharacter (-k) a=faceCharacter k (-a) := by simp [faceCharacter]

private theorem opposite_symbol (k : Face M) : transverseSymbol (-k)=transverseSymbol k := by
  simp only [transverseSymbol,opposite_character,neg_neg]
  ring

private theorem lift_as_transpose (k : Face M) (q : N → ℂ) :
    flightLift k q=(faceProjection n (-k))ᵀ *ᵥ (fun l => q l/M) := by
  funext i
  simp [mulVec,dotProduct,faceProjection,flightLift,transverseWave,opposite_character,ite_mul]
  ring

theorem physical_flight_lift (k : Face M) (q : N → ℂ) :
    complexStiffness (physicalHartree n M hν hg he hs) *ᵥ flightLift k q=
      flightLift k (normalModeMatrix ν 1 ε
        (fun l => hartreeProfile n M hν hg he hs (l,0)) k *ᵥ q) := by
  let v := fun l => hartreeProfile n M hν hg he hs (l,0)
  let K := physicalHartree n M hν hg he hs
  have hv : K=hartreeMatrix ν 1 ε (fun i : Site n M => v i.1) := by
    unfold K physicalHartree
    congr 1
    exact funext fun i => physical_hartree_constant_on_layer hν hg he hs i.1 i.2 0
  have hK : (complexStiffness K)ᵀ=complexStiffness K := by
    ext i j : 1
    have e := (physical_Hartree_posDef (n:=n) (M:=M) hν hg he hs).isHermitian.apply i j
    have a : K j i=K i j := by simpa using e
    exact congrArg Complex.ofReal a
  have hN : (normalModeMatrix ν 1 ε v (-k))ᵀ=normalModeMatrix ν 1 ε v k := by
    simp [normalModeMatrix,transpose_mul,opposite_symbol]
  have a := congrArg Matrix.transpose (fourier_stiffness_intertwines ν 1 ε v (-k))
  rw [←hv,transpose_mul,transpose_mul,hK,hN] at a
  rw [lift_as_transpose,lift_as_transpose,mulVec_mulVec,show physicalHartree n M hν hg he hs=K from rfl,
    a,←mulVec_mulVec]
  congr 1
  funext l
  simp only [mulVec,dotProduct,Finset.sum_div,mul_div_assoc,v]

end
end SlabHeat3D
