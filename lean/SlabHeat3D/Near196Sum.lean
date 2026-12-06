import SlabHeat3D.Near196Old
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "P" => Equiv.Perm (Fin (k+3))
local notation "Y" => ComplexSlots J (k+3)

/-- R22 (196) includes the factor three of the two-leg action in (194). -/
def response196 (B η : ℝ) (K : Y) :=
  sourceRead ν 1 ε (B*n) (η/n) (physicalGrade p zero_le_one a U
    ((3*(Real.sqrt n:ℂ)) • selectedDrift U U⁻¹ K))

variable {B η : ℝ} {f : ComplexSlots (SlabCoord (Site n M)) (k+3) →ₗ[ℂ] ℂ}
    (hf : ∀ K,bracket196 p a s B η K=f K ∧ ‖f K‖≤readCost196 B (k+3)*layerSize K)

include hf in
theorem response_eq196 (K : symmetricTensors J (k+3)) :
    response196 p a s B η K.val=3*(Real.sqrt n:ℂ)*f (selectedDrift U U⁻¹ K.val) := by
  let D := selectedDrift U U⁻¹ K.val
  let z := 3*(Real.sqrt n:ℂ)
  have eq : symSlots (z • D)=z • D := by
    rw [sym_slots_smul,sym_slots_fixed (K:=D) (fun σ => funext (selected_drift_symmetric _ _ K.property σ))]
  have u := (hf (z • D)).1
  rw [bracket196,eq,map_smul] at u
  exact u

include hf in
theorem sum196 {ι : Type} [Fintype ι] (Z : ι → Y) :
    response196 p a s B η (symSlots (∑ i,Z i))=
      (3*(((k+3).factorial:ℝ)⁻¹:ℝ) : ℂ)*
        ∑ e : LegPair (k+3),∑ σ : P,∑ i,(Real.sqrt n:ℂ)*term196 p a s B η σ e (Z i) := by
  let K := symSlots (∑ i,Z i)
  rw [response_eq196 p a s hf ⟨K,sym_mem196 _⟩]
  have eq : selectedDrift U U⁻¹ K=∑ e : LegPair (k+3),markMap196 U e K := by
    funext v
    rw [Finset.sum_apply]
    rfl
  change 3*(Real.sqrt n:ℂ)*f (selectedDrift U U⁻¹ K)=_
  rw [eq]
  have h : K=((((k+3).factorial:ℝ)⁻¹:ℝ):ℂ) • ∑ σ : P,permMap196 σ (∑ i,Z i) := rfl
  rw [h]
  simp only [term196,fun X₀ => (hf X₀).1,map_sum,map_smul,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun σ _ => sum_congr rfl fun i _ => ?_
  change _ * (_ * f (marked196 U e (Z i ∘ slotPerm σ)))=_
  ring

include hf in
theorem response_bound196 (hn : 0<n) (K : symmetricTensors J (k+3)) {q : ℝ}
    (small : pairAtZero U⁻¹ K.val≤(Real.sqrt n)⁻¹*q) :
    ‖response196 p a s B η K.val‖≤
      (3*readCost196 B (k+3)*(2*((k+3:ℕ):ℝ)^2*(1+1/ν)^2))*q := by
  rw [response_eq196 p a s hf,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),show ‖(3:ℂ)‖=3 by norm_num]
  have z : layerSize (selectedDrift U U⁻¹ K.val)≤
      2*((k+3:ℕ):ℝ)^2*(1+1/ν)^2*((Real.sqrt n)⁻¹*q) := by
    refine (selected_read_length (k:=k+2) p zero_le_one a s K.val).trans ?_
    exact mul_le_mul_of_nonneg_left small (by positivity)
  refine (mul_le_mul_of_nonneg_left ((hf (selectedDrift U U⁻¹ K.val)).2.trans (mul_le_mul_of_nonneg_left z
    (by unfold readCost196; positivity))) (by positivity)).trans_eq ?_
  have hp : 0<Real.sqrt n := by positivity
  field_simp

end
end SlabHeat3D.EulerSum
