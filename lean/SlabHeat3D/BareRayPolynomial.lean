import SlabHeat3D.BareIntegratedPair
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix

local notation "Entries" => Bool → Bool → PacketPoint → ℂ

/-- Read the positive branch of the same Fejér matrix used for the
original slab. This is a scalar trigonometric polynomial. -/
def bareRayModes (F : Entries) (n : ℕ) (u : Bool × Bool × FejerIndex n) : ScalarMode :=
  let r := u.2.2
  ⟨conj (energyPolar true u.1)*fejerEntry (F u.1 u.2.1) r*energyPolar true u.2.1,
    fejerFreq r.2.1,fejerFreq r.1,fejerFreq r.2.2.1,fejerFreq r.2.2.2⟩

theorem bare_ray_modes (F : Entries) (n : ℕ) :
    scalarPolynomial (bareRayModes F n)=barePolarRead (slabSymbol (fejerPolynomial F n)) true := by
  have e (x : PacketPoint) (i j : Bool) :
      slabSymbol (fejerPolynomial F n) x i j=
        ∑ r : FejerIndex n,fejerEntry (F i j) r*fejerCharacter r x := by
    unfold slabSymbol
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro r _
    simp [Fintype.sum_prod_type,fejerPolynomial,modeSymbol,fejerMode,modeValue,modePhase,
      fejerCharacter,mul_assoc]
  funext x
  rw [scalarPolynomial,Fintype.sum_prod_type,barePolarRead]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [e,mul_sum,sum_mul]
  apply sum_congr rfl
  intro r _
  simp only [scalarModeValue,bareRayModes,fejerCharacter]
  ring

theorem bare_branch_read (f : PacketPoint → ℂ) :
    barePolarRead (branchMatrix f) true=f := by
  funext x
  unfold barePolarRead branchMatrix
  simp only [mul_assoc,←mul_sum,polar_symbol_action]
  simp_rw [mul_left_comm (conj (energyPolar true _)) (branchAmplitude f x true),←mul_sum]
  rw [polar_inner,if_pos rfl,mul_one]
  rfl

private theorem ray_branches {L : ℝ} {a : ℕ → PacketPoint → ℂ} {f : PacketPoint → ℂ}
    (h : RayShortLimit L (fun n _ => a n) (fun _ => f)) :
    RayMatrixLimit L (fun n _ => branchMatrix (a n)) (fun _ => branchMatrix f) := by
  intro i j
  have k (z : ℂ) := ray_short_fixed L (f:=fun _ _ => z) continuous_const
  simp only [branchMatrix,polarSymbol,Fintype.sum_bool,branchAmplitude,
    Bool.false_eq_true,if_true,if_false]
  exact ray_short_add
    (ray_short_mul (ray_short_mul h (k _)) (k _))
    (ray_short_mul (ray_short_mul (ray_short_reverse h) (k _)) (k _))

theorem bare_ray_input_limit {L : ℝ} {F : Entries} {f : PacketPoint → ℂ}
    (h : RayMatrixLimit L (fun n _ x => slabSymbol (fejerPolynomial F n) x)
      (fun _ => branchMatrix f)) :
    RayShortLimit L (fun j _ => scalarPolynomial (bareRayModes F j)) (fun _ => f) := by
  simp only [bare_ray_modes]
  simpa only [bare_branch_read] using ray_short_polar h

theorem bare_ray_branches {L : ℝ} {F : Entries} {f : PacketPoint → ℂ}
    (h : RayMatrixLimit L (fun n _ x => slabSymbol (fejerPolynomial F n) x)
      (fun _ => branchMatrix f)) :
    RayMatrixLimit L (fun n _ => branchMatrix (scalarPolynomial (bareRayModes F n)))
      (fun _ => branchMatrix f) := by
  exact ray_branches (bare_ray_input_limit h)

end
end SlabHeat3D
