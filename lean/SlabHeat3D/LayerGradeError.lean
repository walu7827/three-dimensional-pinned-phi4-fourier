import SlabHeat3D.LayerGradeInput
import SlabHeat3D.QuadraticLayerInput
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℕ → ℝ} {w : ℕ → ℝ → ℂ} {C D r : ℝ}
local notation "L" => layerRate ν g C
local notation "A₀" => markIntegral (R 0) (w 0)
local notation "D₀" => timeSize (R 0) (w 0)

local notation "Ph" => Phase n M
local notation "γ" => gibbs n M ν g ε

/-- R20 (176) on the actual iterated coefficient from (183).
Use the Gram budget at this layer. The next coefficient is exactly
X_{j+1}. Pairing with the true source and the endpoints of (178)
remain separate steps. -/
theorem layer_grade_error (hn : 0<n) {c : ℝ} (control : LayerControl U D c)
    (K : ComplexSlots J 2) {j : ℕ} (hj : 0<j) (hr : 0<r)
    (windows : layerWindows R w r j) (win : (∑ i ∈ range j,R i)≤D)
    (hc : fullGradeExponent ν g≤C)
    (small : ε*Real.exp (C*((2:ℝ)*j+3)^4)≤1/10) :
    let S := symmetricTensors J (layerPred j+1)
    let F := layerFactor c j*laterProduct R j*layerSize K
    let G := if j=1 then A₀ else A₀+D₀/Real.sqrt r
    ∃ (Y : S) (O : S →ₗ[ℂ] (Ph → ℂ)) (E : S ≃ₗ[ℂ] S) (Q : S →ₗ[ℂ] S),
      Y.val=layerY U R w K j ∧
      DiagonalGradeEstimate U ν g ε (Real.exp (diagonalExponent ν g*((2:ℝ)*j+3)^4)) O E Q ∧
      ∃! u : Ph → ℂ,IsGibbsGrade U γ (nextLayerX U R w K j) u ∧
        Integrable (fun x => ‖(equilibriumAction ν g ε (O Y)-
          O (harmonicTensor U Y)-(ε:ℂ) • u) x‖^2) γ ∧
        Real.sqrt (testPower ν g ε (equilibriumAction ν g ε (O Y)-
          O (harmonicTensor U Y)-(ε:ℂ) • u))≤
          Real.exp (C*((2:ℝ)*j+3)^4)*F*ε*(G+ε*D₀) := by
  intro S F G
  have eq : ((2*j+2:ℕ):ℝ)+1=2*(j:ℝ)+3 := by push_cast; ring
  have hb := layer_degree j
  obtain ⟨O,E,Q,h,t⟩ := full_grade_comparison (M:=M) hν hg he hs hn hb.le hc (by rw [eq]; exact small)
  rw [eq] at h t
  let Y : S := ⟨layerY U R w K j,layer_symmetric U K hj windows⟩
  refine ⟨Y,O,E,Q,rfl,h,?_⟩
  obtain ⟨u,⟨hu,i,b⟩,_⟩ := t Y
  refine ⟨u,⟨hu,i,?_⟩,fun v hv => gibbs_grade_unique hν hg he hv.1 hu⟩
  obtain ⟨p,q⟩ := layer_grade_inputs control K hj hr windows win
  change pairAtZero U⁻¹ Y.val≤F*G at p
  change cLength Y.val/Real.sqrt V≤F*D₀ at q
  exact b.trans ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left p he)
    (mul_le_mul_of_nonneg_left q (sq_nonneg ε))) (Real.exp_pos _).le).trans_eq (by ring))

end
end SlabHeat3D
