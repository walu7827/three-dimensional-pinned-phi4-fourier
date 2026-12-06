import SlabHeat3D.Transfer44Blocks
import SlabHeat3D.Transfer44Chart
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

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

/-- A physical row after returning from energy coordinates. -/
def chartRows44 (D : Root) (X : Mat) (i : S) := (X*complexChart D) (.inl i)

theorem chartRows44_momentum (D : Root) (X : Mat) (i l : S) :
    returnMomentum (chartRows44 D X) i l=X (.inl i) (.inr l) := by
  simp [returnMomentum,chartRows44,Matrix.mul_apply,Fintype.sum_sum_type,complexChart,chartEntry,
    apply_ite Complex.ofReal,mul_ite]

theorem chartRows44_position (X : Mat) (i l : S) :
    rowJoin (chartRows44 U X) (cov44 U) i l=(X*complexChart U⁻¹) (.inl i) (.inl l) := by
  let H := nativeTwoTime U (physicalHartree n M p zero_le_one a s)⁻¹ 0
  have e : H=complexChart U⁻¹*complexChart U⁻¹ := by
    have z : evolutionMatrix U 0=1 := by
      ext j k : 1
      simp [evolutionMatrix,coefficient_entry_zero,Matrix.one_apply,eq_comm,apply_ite]
    unfold H
    rw [native_two_time_chart p a s,z,one_mul]
  have h : X*complexChart U*Hᵀ=X*complexChart U⁻¹ := by
    rw [e,Matrix.transpose_mul,chart_transpose (physical_energy_root_posDef p zero_le_one a s).inv,
      ←Matrix.mul_assoc,Matrix.mul_assoc X,short_chart_cancel _ _
        (physical_energy_root_inverse p zero_le_one a s).2.1,Matrix.mul_one]
  rw [cov44_zero p a s,←h]
  rfl

theorem switch44_entry (X Y : Mat) (i : S) :
    (X*switch44 (complexChart U⁻¹)*Yᵀ) (.inl i) (.inl i)=
      ∑ l : S,(X (.inl i) (.inr l)*(Y*complexChart U⁻¹) (.inl i) (.inl l)+
        (X*complexChart U⁻¹) (.inl i) (.inl l)*Y (.inl i) (.inr l)) := by
  have sym (j l : S) : U⁻¹ j l=U⁻¹ l j :=
    congrArg (fun A : Root => A l j) (physical_energy_root_inverse p zero_le_one a s).2.2
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type,switch44,
    complexChart,chartEntry,Complex.ofReal_zero,mul_zero,sum_const_zero,zero_add,add_zero,
    sum_add_distrib]
  congr 1
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by rw [sym]; ring

/-- Both derivative placements give the *single* diagonal in (93).
The covariance next to a physical position leaves one inverse root. -/
theorem transfer44_exchange (X Y : Mat) (i : S) :
    (∑ l,exchange44 (chartRows44 U X) (chartRows44 U Y) (cov44 U) i l)=
      (X*switch44 (complexChart U⁻¹)*Yᵀ) (.inl i) (.inl i) := by
  simp only [switch44_entry p a s,exchange44,chartRows44_momentum,chartRows44_position p a s]

theorem transfer44_rows (A : Mat) (t : ℝ) :
    native44 U A t 0=chartRows44 U (complexChart U⁻¹*evolutionMatrix U t) ∧
    native44 U A t 3=chartRows44 U (moveRows44 A*evolutionMatrix U t) := by
  rw [native44_product p a s,physical_evolution_chart]
  have h := short_chart_cancel _ _ (physical_energy_root_inverse (n:=n) (M:=M) p zero_le_one a s).2.1
  rw [←Matrix.mul_assoc (complexChart U⁻¹),←Matrix.mul_assoc,
    ←Matrix.mul_assoc,Matrix.mul_assoc A (complexChart U),h,Matrix.mul_one]
  exact ⟨rfl,rfl⟩

end
end SlabHeat3D.EulerSum
