import SlabHeat3D.Join199Read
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

variable (B : ℝ)
local notation "S₀" => fun η => sourceRead (M:=M) ν 1 ε (B*n) (η/n)

local notation "Tₖ" => symmetricTensors J (k+3)
local notation "Lₖ" => symmetricTensors J (k+1)
local notation "G" => physicalGradeMap p zero_le_one a U
local notation "H" => harmonicAction U
local notation "Z₀" => equilibriumAction ν 1 ε

/-- The output in (195) uses exactly the diagonal projection of (194). -/
theorem split199 {r : ℝ} {A : Tₖ →ₗ[ℂ] (Phase n M → ℂ)}
    {E : Tₖ ≃ₗ[ℂ] Tₖ} {Q : Tₖ →ₗ[ℂ] Tₖ}
    (d : DiagonalGradeEstimate U ν 1 ε r A E Q)
    {K : Tₖ} {Y : Lₖ} (h : IsDescent195 p zero_le_one a s K Y) :
    Z₀ (G K.val)-(ε:ℂ) • G (complexRaiseMap U⁻¹ K.val)-G (Q K).val=G Y.val := by
  obtain ⟨q,v,h⟩ := h
  have e : (G).comp (Tₖ).subtype=A := by
    apply LinearMap.ext
    intro x
    exact physical_grade_eq p zero_le_one a (d.grade x)
  rw [e] at v
  rw [(d.projection _ _).mp v] at h
  exact h

/-- Remainder from (178) on an arbitrary coefficient of the current layer. -/
def generator199 (x : ComplexSlots J (k+3)) :=
  Z₀ (G x)-G (H x)-(ε:ℂ) • G (complexRaiseMap U⁻¹ x)

theorem scale_generator199 (x : ComplexSlots J (k+3)) (r : ℝ) :
    generator199 p a s ((r:ℂ) • x)=(r:ℂ) • generator199 p a s x := by
  have h : H ((r:ℂ) • x)=(r:ℂ) • H x := harmonic_complex_scale U _ x
  rw [generator199,generator199,h,map_smul,map_smul,map_smul,map_smul,
    real_action199 (f:=G x) (grade_growth (physical_grade_spec p zero_le_one a U x)),smul_sub,smul_sub,
    smul_comm (ε:ℂ) (r:ℂ)]

theorem pair_split199 (hn : 0<n) (hb : 0≤B) (η : ℝ)
    {r : ℝ} {A : Tₖ →ₗ[ℂ] (Phase n M → ℂ)}
    {E : Tₖ ≃ₗ[ℂ] Tₖ} {Q : Tₖ →ₗ[ℂ] Tₖ}
    (d : DiagonalGradeEstimate U ν 1 ε r A E Q)
    {K : Tₖ} {Y : Lₖ} (h : IsDescent195 p zero_le_one a s K Y) :
    S₀ η (generator199 p a s K.val)=
      S₀ η (G ((Q K).val-H K.val))+S₀ η (G Y.val) := by
  have ht : 0≤B*(n:ℝ) := by positivity
  have u := split199 p a s d h
  let X₁ := G ((Q K).val-H K.val)
  have eq : generator199 p a s K.val=X₁-(-G Y.val) := by
    unfold generator199 X₁
    rw [map_sub,←u]
    abel
  have i := temperate_complex_mem p zero_le_one a
    (grade_growth (physical_grade_spec p zero_le_one a U ((Q K).val-H K.val)))
  have v := temperate_complex_mem p zero_le_one a
    (grade_growth (physical_grade_spec p zero_le_one a U Y.val))
  dsimp only
  rw [eq,source_read_sub p zero_le_one a hn (η/n) ht (f:=X₁) (u:=-G Y.val) i v.neg,
    ←neg_one_smul ℂ (G Y.val),source_read_smul,neg_one_mul,sub_neg_eq_add]

end
end SlabHeat3D.EulerSum
