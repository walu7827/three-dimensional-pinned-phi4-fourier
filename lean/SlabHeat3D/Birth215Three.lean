import SlabHeat3D.Birth215Base
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {X I J : Type}

private def firstLeg215 : (X × J × J × J) ≃ J × X × J × J where
  toFun y := (y.2.1,y.1,y.2.2.1,y.2.2.2)
  invFun z := (z.2.1,z.1,z.2.2.1,z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def two215 : (X × J × J × J) ≃ J × X × J × J where
  toFun y := (y.2.2.1,y.1,y.2.1,y.2.2.2)
  invFun z := (z.2.1,z.2.2.1,z.1,z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def three215 : (X × J × J × J) ≃ J × X × J × J where
  toFun y := (y.2.2.2,y.1,y.2.1,y.2.2.1)
  invFun z := (z.2.1,z.2.2.1,z.2.2.2,z.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [Fintype X] [Fintype J] [DecidableEq J]

def mixed215 (b : X → I → ℝ → ℂ) (f g h : ℝ → I → J → ℝ) (y : X × J × J × J) (t : ℝ) :=
  ∑ i,((f t i y.2.1:ℂ)*g t i y.2.2.1*h t i y.2.2.2)*b y.1 i t

theorem turn_three215 (A : Matrix J J ℝ) {v : ℝ → ℝ} (cv : Continuous v)
    {R B : ℝ} (bp : 0≤B) (w : ∀ t ∈ Icc (0:ℝ) R,|v t|≤B)
    (b : X → I → ℝ → ℂ) (f : ℝ → I → J → ℝ)
    {D : ℝ} (h : timeBound215 R (mixed215 b f f f) D) :
    let d := fun t i => NormedSpace.exp (v t • A) *ᵥ f t i
    timeBound215 R (mixed215 b d d d) ((Real.exp (B*‖A‖))^3*D) := by
  intro d
  have e0 (f g h₀ : ℝ → I → J → ℝ) : turn215 firstLeg215 A v (mixed215 b f g h₀)=
      mixed215 b (fun t i => NormedSpace.exp (v t • A) *ᵥ f t i) g h₀ := by
    funext y t
    simp only [turn215,leg215,mixed215,Matrix.mulVec,dotProduct,Complex.ofReal_sum,
      Complex.ofReal_mul,firstLeg215,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
  have e1 (f g h₀ : ℝ → I → J → ℝ) : turn215 two215 A v (mixed215 b f g h₀)=
      mixed215 b f (fun t i => NormedSpace.exp (v t • A) *ᵥ g t i) h₀ := by
    funext y t
    simp only [turn215,leg215,mixed215,Matrix.mulVec,dotProduct,Complex.ofReal_sum,
      Complex.ofReal_mul,two215,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
  have e2 (f g h₀ : ℝ → I → J → ℝ) : turn215 three215 A v (mixed215 b f g h₀)=
      mixed215 b f g (fun t i => NormedSpace.exp (v t • A) *ᵥ h₀ t i) := by
    funext y t
    simp only [turn215,leg215,mixed215,Matrix.mulVec,dotProduct,Complex.ofReal_sum,
      Complex.ofReal_mul,three215,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
  have q := ((h.turn firstLeg215 A cv bp w).turn two215 A cv bp w).turn three215 A cv bp w
  rw [e0,e1,e2] at q
  rw [pow_succ,pow_two,mul_assoc,mul_assoc]
  exact q

end
end SlabHeat3D.EulerSum
