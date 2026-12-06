import SlabHeat3D.Parts44Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

/-- H_* in (126), including the zero momentum rows and columns. -/
def scaledGap44 (W : Root) (ν ε : ℝ) : Mat :=
  Matrix.fromBlocks (scaledPosition44 W ν ε) 0 0 0

def energyPair44 (W : Root) (ν ε : ℝ) : Mat :=
  complexChart W*driftPair44 W (scaledGap44 W ν ε)*(complexChart W)ᵀ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

theorem scaledGap44_restore (hp : 0<ε) :
    Matrix.of (delta44 U ν ε)=(ε:ℂ)^2 • scaledGap44 U ν ε := by
  have g : (ε:ℂ)^2≠0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne')
  ext i j : 1
  cases i <;> cases j <;> rename_i i j <;>
    obtain ⟨_,u,v,w⟩ := static44_blocks (n:=n) (M:=M) p a s i j
  · simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,scaledGap44,
      Matrix.fromBlocks_apply₁₁,scaledPosition44]
    rw [mul_div_cancel₀ _ g]
  · simp [scaledGap44,u]
  · simp [scaledGap44,v]
  · simp [scaledGap44,w]

/-- The two mixed blocks have different orders of multiplication on
the finite slab. No commutation or removal of the faces is used here. -/
theorem energyPair44_blocks :
    let V := complexStiffness U
    let H := V*scaledPosition44 U ν ε*V
    energyPair44 U ν ε=Matrix.fromBlocks 0 (-(H*V)) (-(V*H)) 0 := by
  intro V H
  let C := complexChart U
  let E := (energyDriftMatrix U).map Complex.ofReal
  let D := scaledGap44 U ν ε
  have u : C*drift44 U=E*C := by
    unfold C drift44
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,short_chart_cancel _ _
      (physical_energy_root_inverse p zero_le_one a s).2.1,Matrix.one_mul]
  have v : (drift44 U)ᵀ*Cᵀ=Cᵀ*Eᵀ := by rw [←Matrix.transpose_mul,u,Matrix.transpose_mul]
  have e : energyPair44 U ν ε=E*(C*D*Cᵀ)+(C*D*Cᵀ)*Eᵀ := by
    change C*(drift44 U*D+D*(drift44 U)ᵀ)*Cᵀ=_
    rw [Matrix.mul_add,Matrix.add_mul,←Matrix.mul_assoc C (drift44 U),u]
    simp only [Matrix.mul_assoc,v]
  have c : C=Matrix.fromBlocks V 0 0 1 := by
    ext i j : 1
    cases i <;> cases j <;> simp [C,V,complexChart,chartEntry,complexStiffness,
      Matrix.one_apply,apply_ite]
  have r : Vᵀ=V := by
    ext i j : 1
    exact congrArg (fun A : Mat => A (.inl i) (.inl j))
      (chart_transpose (physical_energy_root_posDef p zero_le_one a s))
  have f : E=Matrix.fromBlocks 0 V (-V)
      ((-Matrix.diagonal (friction (n:=n) (M:=M))).map Complex.ofReal) := by
    ext i j : 1
    cases i <;> cases j <;> first | rfl | simp [E,V,energyDriftMatrix,complexStiffness]
  rw [e,c,f]
  simp [D,scaledGap44,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add,r,H]

end
end SlabHeat3D.EulerSum
