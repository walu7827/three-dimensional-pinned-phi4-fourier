import SlabHeat3D.M4DirLevelSlab
import SlabHeat3D.M4Ret2ConcS

/-!
# M4, pr:dir-energy: the second-line errors of the return, as a symbol and a band

The per-leg error of `ret2_concreteS` is `y(T(A+B)y+K_3T(e_1y+c_2N)+Ey)+…`; with the near-layer
cross term split by `near_cross_le` it is at most `c\,y^2+B\,b` (`ret2_term_leS`), and summed over
legs, with `y_h^2=W_h(1)` and `b_h=W_h(E_R)`, it is `\sum_hW_h(6c\,I+6B\,E_R)` (`ret2_sum`): the shape
that `level_hS_shift` puts into the symbol `Q'`.
-/

namespace SlabHeat3D
open Matrix Finset FiniteMin Tensor EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- `ret2_term_le` with the weight-change term `E y^2` of `ret2_concreteS`. -/
theorem ret2_term_leS {κ : Type*} [Fintype κ] {y T A B K3 e1 c2 N E A2 A3 b3 ρ ζ C bR D θ Kb bN b P : ℝ}
    (p : κ → ℝ) (hy : 0 ≤ y) (hT : 0 ≤ T) (hA3 : 0 ≤ A3) (hC : 0 ≤ C) (hKb : 0 ≤ Kb) (hρ : 0 ≤ ρ)
    (hp : ∀ r,p r ≤ P*y) (hb3 : b3 ≤ b) (hbR : bR ≤ b) (hbN : bN ≤ b)
    (hN : K3*T*c2*y*N ≤ θ*y^2+Kb*bN) :
    y*(T*(A+B)*y+K3*(T*(e1*y+c2*N))+E*y)+(T*A2*y^2+T*A3*b3)+∑ r,(1/2)*(T*ρ)*(p r*y)+(ζ*y^2+C*bR)+
        D*(1+T)^(-(1:ℝ)/6)*y^2 ≤
      (T*(A+B)+K3*T*e1+E+T*A2+Fintype.card κ*((1/2)*(T*ρ)*P)+ζ+D*(1+T)^(-(1:ℝ)/6)+θ)*y^2+(T*A3+C+Kb)*b := by
  have := ret2_term_le (A:=A) (B:=B) (e1:=e1) (A2:=A2) (ζ:=ζ) (D:=D) p hy hT hA3 hC hKb hρ hp hb3 hbR hbN hN
  nlinarith

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

/-- **The legs summed**: per-leg errors `\le c\,‖Y_h‖^2+B⟨E_RY_h,Y_h⟩` give
`6\sum_hE_h\le\sum_hW_h(6c\,I+6B\,E_R)`. -/
theorem ret2_sum {j : ℕ} {Sw : Matrix J J ℝ} (Z : Ten J j) (Y : Fin j → Ten J j)
    (hY : ∀ h W,wLeg Sw h W Z=inner ℝ (Y h) (legOp W h (Y h))) (hY2 : ∀ h,‖Y h‖^2=wLeg Sw h 1 Z)
    (Eh : Fin j → ℝ) {c B : ℝ} (R : ℕ)
    (hE : ∀ h,Eh h ≤ c*‖Y h‖^2+B*inner ℝ (legOp (faceBand (n:=n) (M:=M) R) h (Y h)) (Y h)) :
    6*∑ h,Eh h ≤ ∑ h,wLeg Sw h ((6*c) • (1 : Matrix J J ℝ)+(6*B) • faceBand (n:=n) (M:=M) R) Z := by
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [wLeg_add,wLeg_smul,wLeg_smul,← hY2,hY,real_inner_comm]
  have := hE h
  nlinarith

end
end SlabHeat3D
