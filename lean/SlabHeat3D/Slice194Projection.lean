import SlabHeat3D.Slice194Norm
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {k L : ℕ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "V" => slabVolume n M
local notation "Z" => ComplexSlots (SlabCoord (Site n M)) (L+1+1)
local notation "Pr" => fun (K : ComplexSlots (SlabCoord (Site n M)) (L+1+1)) i => energyAppellTensor U γ (headSlices K i)-physicalGrade p zero_le_one a U (headSlices K i)
local notation "Sm₀" => ε*Real.exp (max 0 (degreeExponent ν 1)*((L:ℝ)+1)^4)≤1/10
open Fin.CommRing

/-- Sum over every lower degree before dropping the derivative
coordinate. Apply the same principal inverse to every slice. -/
theorem slice_project194 (sm : Sm₀) (K : Z) {r : ℝ}
    (h : (∑ k : Fin (L+1),stack194 (fun i =>
      layerSize (act194 (energyAppellGram U γ (k:=k.val)) (headSlices K i))))≤r) :
    (∀ i,Integrable (fun x => ‖Pr K i x‖^2) γ) ∧
    (∑ i,∫ x,‖Pr K i x‖^2 ∂γ)/V≤8*r^2 := by
  let f := fun (k : Fin (L+1)) i =>
    layerSize (act194 (energyAppellGram U γ (k:=k.val)) (headSlices K i))
  let b := fun i => ∑ k,f k i
  have t : stack194 b≤r := (stack_sum194 univ f).trans h
  obtain ⟨T,right,_,bound⟩ := principal_gram_inverse (n:=n) (M:=M)
    p zero_le_one a s (le_refl L) le_rfl sm
  have w (i) : projection194 p a s (headSlices K i) (b i) :=
    project194 p a s sm T right bound _ (columns194 p a s _ (le_refl (b i))).2
  refine ⟨fun i => (w i).1,?_⟩
  rw [sum_div]
  refine (sum_le_sum (fun i _ => (w i).2.1)).trans ?_
  rw [←mul_sum,←stack_sq194]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (stack_pos194 _) t 2) (by norm_num)

end
end SlabHeat3D.EulerSum
