import SlabHeat3D.MeanBlocks
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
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

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
open Matrix
local notation "Δ" => gap149 U ν ε
local notation "Rows" => S → J → ℂ
local notation "castM" => (fun T : Root => fun i j => (T i j:ℂ))
local notation "N" => -(K*Δ*K)
local notation "E" => energyPair44 U ν ε

/-- Both placements in (150), using symmetry of the middle matrix
before pairing. No complex conjugation enters this read. -/
def both151 (W L : Root) (Y T : Rows) (i : S) :=
  cPair (castM L) (returnMomentum Y i) (rowJoin T (cov44 W) i)+
  cPair (castM L) (returnMomentum T i) (rowJoin Y (cov44 W) i)

theorem single151 (L : Root) (X Y : Mat) (i : S) :
    cPair (castM L) (returnMomentum (chartRows44 U X) i)
      (rowJoin (chartRows44 U Y) (cov44 U) i)=
    ∑ j : S,∑ l : S,X (.inl i) (.inr l)*complexStiffness (L*U⁻¹) l j*Y (.inl i) (.inl j) := by
  have h (l j : S) : U⁻¹ j l=U⁻¹ l j :=
    congrArg (fun T : Root => T l j) (physical_energy_root_inverse p zero_le_one a s).2.2
  rw [sum_comm (f:=fun j l : S =>
    X (.inl i) (.inr l)*complexStiffness (L*U⁻¹) l j*Y (.inl i) (.inl j))]
  unfold cPair
  refine sum_congr rfl fun l _ => ?_
  simp only [chartRows44_momentum,chartRows44_position p a s,complexStiffness,
    map_apply,Complex.ofRealHom_eq_coe,Matrix.mul_apply,Fintype.sum_sum_type,
    complexChart,chartEntry,Complex.ofReal_zero,mul_zero,sum_const_zero,add_zero,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun r _ => by rw [h j r]; ring

theorem read151 (hp : 0<ε) (X Y : Mat) (i : S) :
    both151 U N (chartRows44 U X) (chartRows44 U Y) i=
      (ε:ℂ)^2*(X*E*Yᵀ) (.inl i) (.inl i) := by
  have e := congrArg (fun T : Mat => (X*T*Yᵀ) (.inl i) (.inl i)) (blocks151 p a s hp)
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_apply,smul_eq_mul] at e
  rw [e,both151,single151 p a s,single151 p a s]
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,transpose_apply,fromBlocks_apply₁₁,
    fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,zero_apply,mul_zero,
    sum_const_zero,zero_add,add_zero,sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end SlabHeat3D.EulerSum
