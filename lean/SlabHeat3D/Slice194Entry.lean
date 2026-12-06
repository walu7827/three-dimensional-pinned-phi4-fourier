import SlabHeat3D.Slice194Derivative
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {L : ℕ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "O" => physicalGrade p zero_le_one a U
local notation "D" => (L+1+1:ℕ)
local notation "Z" => ComplexSlots (SlabCoord (Site n M)) (L+1+1)
local notation "Sm" => ε*Real.exp (2*gradeExponent ν 1*((((L+1+1):ℕ):ℝ)+1)^4)≤1/10
local notation "Pr" => lowSlice194 p a s
local notation "Er" => lowDerivative194 p a s
open Fin.CommRing
local notation "Main" => fun (K : ComplexSlots (SlabCoord (Site n M)) (L+1+1)) i => energyAppellTensor U γ (headSlices K i)
local notation "B₀" => energyDriftMatrix U
local notation "Pair" => slicePair U γ

/-- R22 (194), both directions of the low cross pairing. Orthogonality
moves the projection to the other slot separately in each direction. -/
theorem cross_entry194 (sm : Sm) {H K : Z}
    (hh : ∀ σ t,H (slotPerm σ t)=H t) (hk : ∀ σ t,K (slotPerm σ t)=K t) (i r : J) :
    let f := energyPartial U⁻¹ i (O H)
    let g := energyPartial U⁻¹ r (O K)
    Integrable (fun x => conj (f x)*g x) γ ∧
    (∫ x,conj (f x)*g x ∂γ)=
      (D:ℂ)^2*(∫ x,conj (Main H i x)*Main K r x ∂γ)-
      (D:ℂ)*(∫ x,conj (Er H i x)*Pr K r x ∂γ)-
      (D:ℂ)*(∫ x,conj (Pr H i x)*Er K r x ∂γ)+
      (∫ x,conj (Er H i x)*Er K r x ∂γ) := by
  intro f g
  have u := derivative_poly194 p a s sm hh i
  have v := derivative_poly194 p a s sm hk r
  have b := (appell_low_pair p zero_le_one a s
    (physical_grade_spec p zero_le_one a U (headSlices K r)) u).2.2.1
  have c := (appell_low_pair p zero_le_one a s
    (physical_grade_spec p zero_le_one a U (headSlices H i)) v).2.2.2
  have a₁ := energy_tensor_growth U γ (headSlices H i)
  have a₂ := energy_tensor_growth U γ (headSlices K r)
  have e₁ := phase_polys_growth u
  have e₂ := phase_polys_growth v
  have t₁ := (tempered_pair_integrable p zero_le_one a a₁ a₂).const_mul ((D:ℂ)^2)
  have t₂ := (tempered_pair_integrable p zero_le_one a e₁ a₂).const_mul (D:ℂ)
  have t₃ := (tempered_pair_integrable p zero_le_one a a₁ e₂).const_mul (D:ℂ)
  have t₄ := tempered_pair_integrable p zero_le_one a e₁ e₂
  have eq (x) : conj (f x)*g x=
      (D:ℂ)^2*(conj (Main H i x)*Main K r x)-
      (D:ℂ)*(conj (Er H i x)*Main K r x)-
      (D:ℂ)*(conj (Main H i x)*Er K r x)+conj (Er H i x)*Er K r x := by
    rw [derivative194 p a s hh,derivative194 p a s hk]
    simp only [f,g,map_sub,map_mul,map_natCast]
    ring
  simp_rw [eq]
  refine ⟨((t₁.sub t₂).sub t₃).add t₄,?_⟩
  erw [integral_add ((t₁.sub t₂).sub t₃) t₄,integral_sub (t₁.sub t₂) t₃,
    integral_sub t₁ t₂,integral_const_mul,integral_const_mul,integral_const_mul,b,c]
  rfl

theorem cross_identity194 (sm : Sm) {H K : Z}
    (hh : ∀ σ t,H (slotPerm σ t)=H t) (hk : ∀ σ t,K (slotPerm σ t)=K t) :
    (∫ x,conj (O H x)*equilibriumAction ν 1 ε (O K) x ∂γ)-
      (D:ℂ)^2*Pair (Main H) (Main K)=
      Pair (Er H) (Er K)-(D:ℂ)*Pair (Er H) (Pr K)-(D:ℂ)*Pair (Pr H) (Er K) := by
  have t := cross_entry194 p a s sm hh hk
  have e := (integrate_array_pair B₀ (fun i => energyPartial U⁻¹ i (O H))
    (fun i => energyPartial U⁻¹ i (O K)) (fun i r => (t i r).1)).2
  rw [(orthogonal_generator_pair p zero_le_one a s
    (physical_grade_spec p zero_le_one a U H) (physical_grade_spec p zero_le_one a U K)).2.2]
  unfold energyGradientPair
  rw [e]
  unfold slicePair
  simp only [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro i _
  rw [(t i r).2]
  ring

end
end SlabHeat3D.EulerSum
