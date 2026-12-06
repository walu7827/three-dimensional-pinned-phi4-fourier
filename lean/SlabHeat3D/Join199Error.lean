import SlabHeat3D.Join199Split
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
local notation "P₀" => selectedMap196 U
local notation "D₀" => fun x => mult197 k • return197 U true (Equiv.refl _) x
local notation "M₀" => shiftMap199 (star194 U ν ε) U

/-- Subtract the two displayed coefficients of (194) and the positive
triple return of (195) from the actual generator remainder of (178). -/
def secondGap199 (η : ℝ) (x : ComplexSlots J (k+3)) :=
  S₀ η (generator199 p a s x)-
    (3*(ε:ℂ)*S₀ η (G (P₀ x))+(ε:ℂ)^2*S₀ η (G (M₀ x))+
      (ε:ℂ)*S₀ η (G (D₀ x)))

theorem scale_gap199 (η r : ℝ) (x : ComplexSlots J (k+3)) :
    secondGap199 p a s B η ((r:ℂ) • x)=(r:ℂ)*secondGap199 p a s B η x := by
  unfold secondGap199
  dsimp only
  rw [scale_generator199]
  simp only [map_smul]
  rw [smul_comm (mult197 k) (r:ℂ)]
  simp only [source_read_smul]
  ring

theorem gap_bound199 (hn : 0<n) (hb : 0≤B) (η : ℝ)
    (sm : ∀ i ∈ ({k,k+2} : Finset ℕ),
      ε*Real.exp (fullGradeExponent ν 1*(((i+1:ℕ):ℝ)+1)^4)≤1/10)
    {r : ℝ} {A : Tₖ →ₗ[ℂ] (Phase n M → ℂ)}
    {E : Tₖ ≃ₗ[ℂ] Tₖ} {Q : Tₖ →ₗ[ℂ] Tₖ}
    (d : DiagonalGradeEstimate U ν 1 ε r A E Q)
    {K : Tₖ} {Y : Lₖ} (h : IsDescent195 p zero_le_one a s K Y) :
    ‖secondGap199 p a s B η K.val‖≤
      readCost196 B (k+3)*layerSize ((Q K).val-H K.val-
        (3*(ε:ℂ)) • selectedDrift U U⁻¹ K.val-(ε:ℂ)^2 • M₀ K.val)+
      readCost196 B (k+1)*layerSize (Y.val-(ε:ℂ) • D₀ K.val) := by
  have ht : 0≤B*(n:ℝ) := by positivity
  let f := grade200 (M:=M) (k:=k+2) p a s hn ht (η/n)
  let g := grade200 (M:=M) (k:=k) p a s hn ht (η/n)
  let x := (Q K).val-H K.val-(3*(ε:ℂ)) • P₀ K.val-(ε:ℂ)^2 • M₀ K.val
  let y := Y.val-(ε:ℂ) • D₀ K.val
  have eq : secondGap199 p a s B η K.val=f x+g y := by
    rw [secondGap199,pair_split199 p a s B hn hb η d h]
    change f ((Q K).val-H K.val)+g Y.val-
      (3*(ε:ℂ)*f (P₀ K.val)+(ε:ℂ)^2*f (M₀ K.val)+(ε:ℂ)*g (D₀ K.val))=_
    simp only [x,y,map_sub,map_smul,smul_eq_mul]
    ring
  rw [eq,←selected_apply196]
  exact (norm_add_le _ _).trans (add_le_add
    (read_bound199 p a s hn hb η (sm (k+2) (by simp)) x)
    (read_bound199 p a s hn hb η (sm k (by simp)) y))

end
end SlabHeat3D.EulerSum
