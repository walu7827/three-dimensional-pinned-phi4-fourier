import SlabHeat3D.PhysicalGradeRead
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Ph" => Phase n M
local notation "V" => slabVolume n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "TG" => Function.HasTemperateGrowth

local notation "P" => truePair (n:=n) (M:=M) ν g ε
local notation "L" => equilibriumAction ν g ε
variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "O" => physicalGrade hν hg he U
local notation "F" => sourceRead (n:=n) (M:=M) ν g ε T ξ
local notation "S" => symmetricTensors J (k+1)

include hn in
/-- R20 (178) keeps the terminal value signed. The error is the
physical bracket of the actual generator remainder in (176). -/
theorem signed_source_step (ht : 0≤T) (hk : 2≤k) {R : ℝ} (hr : 0<R)
    (x y : S) (hy : y.val=layerIntegral U R (trianglePhase R ξ) x.val)
    (A : S →ₗ[ℂ] (Ph → ℂ)) (ha : ∀ z,IsGibbsGrade U γ z.val (A z))
    {u : Ph → ℂ} (hu : TG u) {b : ℝ}
    (cost : Real.sqrt (testPower ν g ε (L (A y)-A (harmonicTensor U y)-(ε:ℂ) • u))≤b) :
    let err := L (O y.val)-O (harmonicAction U y.val)-(ε:ℂ) • u
    F (O x.val)=F (O (layerMean U R ξ x.val))-portPhase ξ T*P (O y.val) T/(V:ℂ)+
      (ε:ℂ)*F u+F err ∧
    ‖F err‖≤Real.sqrt (T/((n:ℝ)+1))*b := by
  let s := (ξ:ℂ)*Complex.I
  let m := harmonicTensor U y+s • y+x
  have eq : harmonicTensor U y+s • y=m-x := (add_sub_cancel_right _ _).symm
  have me : m.val=layerMean U R ξ x.val := by
    change harmonicAction U y.val+s • y.val+x.val=_
    rw [hy]
    exact sub_eq_iff_eq_add.mp (triangle_generator U hr ξ x.val).symm |>.symm
  have e (z : S) := physical_grade_eq hν hg he (ha z)
  have ub := source_read_bound hν hg he hn ξ ht (temperate_complex_mem hν hg he
    (((action_growth (grade_growth (ha y)) ν g ε).sub
      (grade_growth (ha (harmonicTensor U y)))).sub
      ((Function.HasTemperateGrowth.const (ε:ℂ)).mul hu)))
  dsimp only
  rw [←me,e x,e m,e y,show harmonicAction U y.val=(harmonicTensor U y).val from rfl,e]
  exact ⟨grade_read_identity hν hg he hn ξ ht hk A ha x y m eq hu,
    ub.trans (mul_le_mul_of_nonneg_left cost (Real.sqrt_nonneg _))⟩

theorem next_layer_symmetric (B : Mat) (R : ℕ → ℝ) (w : ℕ → ℝ → ℂ)
    (K : ComplexSlots J 2) (j : ℕ) :
    nextLayerX B R w K j ∈ symmetricTensors J (layerPred (j+1)+1) := by
  change ∀ p v,complexRaise B⁻¹ (layerY B R w K j) (slotPerm p v)=
    complexRaise B⁻¹ (layerY B R w K j) v
  intro p v
  simp only [complexRaise,slot_raise_symmetric B⁻¹ _ p v]

end
end SlabHeat3D
