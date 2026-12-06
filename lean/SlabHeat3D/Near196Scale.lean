import SlabHeat3D.Near196Sum
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix I I ℝ

local notation "Y" => ComplexSlots J (k+3)

def selectedMap196 (A : Mat) : Y →ₗ[ℂ] Y :=
  ∑ e : LegPair (k+3),markMap196 A e

theorem selected_apply196 (A : Mat) (K : Y) :
    selectedMap196 A K=selectedDrift A A⁻¹ K := by
  funext v
  rw [selectedMap196,LinearMap.sum_apply,Finset.sum_apply]
  rfl

/-- The actual term dropped between (178) and (199), at l=j+1.
Y is the unnormalized layer, including its original time weights. -/
def discarded196 (B η : ℝ) (j : ℕ) (x : ComplexSlots J 2) :=
  let R := growingWindows B n
  let y := layerY U R (paperWeights R (fun _ => 1) (η/n)) x (j+1)
  sourceRead ν 1 ε (B*n) (η/n) (physicalGrade p zero_le_one a U
    ((3*(ε:ℂ)^j) • selectedDrift U U⁻¹ y))

theorem scale196 (hn : 0<n) (B η : ℝ) (j : ℕ) (x : ComplexSlots J 2) :
    discarded196 p a s B η j x=((ε:ℂ)*(Real.sqrt n:ℂ))^j*
      response196 p a s B η (slabV195 U B (η/n) x j).val := by
  let R := growingWindows B n
  let y : ComplexSlots J (layerPred j+3) :=
    layerY U R (paperWeights R (fun _ => 1) (η/n)) x (j+1)
  let z := (Real.sqrt n:ℂ)
  have ne : (Real.sqrt n:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos_of_pos (by positivity : 0<(n:ℝ))).ne'
  have eq : (3*(ε:ℂ)^j) • selectedDrift U U⁻¹ y=
      ((ε:ℂ)*z)^j • ((3*z) • selectedDrift U U⁻¹ ((z⁻¹)^(j+1) • y)) := by
    rw [←selected_apply196,←selected_apply196,map_smul,smul_smul,smul_smul]
    congr 1
    rw [mul_pow,pow_succ,inv_pow]
    unfold z
    field_simp
  change sourceRead ν 1 ε (B*n) (η/n) (physicalGradeMap p zero_le_one a U
    ((3*(ε:ℂ)^j) • selectedDrift U U⁻¹ y))=_
  rw [eq,map_smul,source_read_smul]
  rfl

theorem integrable196 (hn : 0<n) {B : ℝ} (hb : 0≤B) (j : ℕ)
    (x : ℝ → ComplexSlots J 2)
    (h : ∀ v,LatePhaseZero (fun _ => 1) n (B*n) (fun η => x η v)) :
    Integrable (fun η => discarded196 p a s B η j (x η)) := by
  let R := growingWindows B n
  let y := fun η => layerY U R (paperWeights R (fun _ => 1) (η/n)) (x η) (j+1)
  have u := late_iterates U R (memLp_const (1:ℂ)) h (j+1)
  let A := (3*(ε:ℂ)^j) • selectedMap196 (k:=layerPred j) U
  have v (i) := late_linear u ((LinearMap.proj i).comp A)
  have g := (late_physical_read p zero_le_one a hn s
    (show 0≤B*(n:ℝ) by positivity) (x:=fun η => A (y η)) v).integrable
  simp only [one_mul,A,LinearMap.smul_apply,selected_apply196] at g
  exact g

end
end SlabHeat3D.EulerSum
