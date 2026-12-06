import SlabHeat3D.MeanPhysical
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

open Matrix

/-- Coefficient action on a quadratic in physical coordinates.
The two propagated rows multiply the drift on their right. -/
def generator152 (W : Root) (D : Mat) : Mat :=
  (drift44 W)ᵀ * D + D * drift44 W

def point152 (W : Root) (A : Mat) (y z : Fin 4) (f : ℝ → S → ℂ)
    (ξ t : ℝ) : Mat :=
  Matrix.of fun b c => portPhase ξ t*
    ∑ i,f t i*(native44 W A t y i b*native44 W A t z i c)

theorem point152_cont (W : Root) (A : Mat) (y z : Fin 4) (f : ℝ → S → ℂ)
    (h : ∀ i,Continuous (fun t => f t i)) (ξ : ℝ) (b c : J) :
    Continuous (fun t => point152 W A y z f ξ t b c) :=
  (phase_cont ξ).mul (continuous_finset_sum _ fun i _ =>
    (h i).mul ((native44_cont W A y i b).mul (native44_cont W A z i c)))

theorem generator152_read (W : Root) (A : Mat) (y z : Fin 4) (f : ℝ → S → ℂ)
    (ξ t : ℝ) (b c : J) :
    generator152 W (point152 W A y z f ξ t) b c=
      portPhase ξ t*∑ i,f t i*
        (((native44 W A t y i ᵥ* drift44 W) b)*native44 W A t z i c+
         native44 W A t y i b*((native44 W A t z i ᵥ* drift44 W) c)) := by
  simp only [generator152,Matrix.add_apply,Matrix.mul_apply,transpose_apply,
    point152,of_apply,vecMul,dotProduct,mul_add,sum_add_distrib,mul_sum,sum_mul]
  congr 1 <;> rw [sum_comm] <;>
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem generator152_integral (W : Root) (F : ℝ → Mat)
    (h : ∀ b c,Continuous (fun t => F t b c)) (L T : ℝ) (b c : J) :
    (∫ t in Icc L T,generator152 W (F t) b c)=
      generator152 W (Matrix.of fun i j => ∫ t in Icc L T,F t i j) b c := by
  have u (j) : IntegrableOn (fun t => drift44 W j b*F t j c) (Icc L T) := (continuous_const.mul (h j c) :
    Continuous (fun t => drift44 W j b*F t j c)).integrableOn_Icc (μ:=volume) (a:=L) (b:=T)
  have v (j) : IntegrableOn (fun t => F t b j*drift44 W j c) (Icc L T) := ((h b j).mul (continuous_const (y:=drift44 W j c))).integrableOn_Icc (μ:=volume)
    (a:=L) (b:=T)
  simp only [generator152,Matrix.add_apply,Matrix.mul_apply,transpose_apply,of_apply]
  rw [integral_add (integrable_finset_sum univ (fun j _ => u j))
    (integrable_finset_sum univ (fun j _ => v j)),
    integral_finset_sum _ (fun j _ => u j),integral_finset_sum _ (fun j _ => v j)]
  simp only [integral_const_mul,integral_mul_const]

end
end SlabHeat3D.EulerSum
