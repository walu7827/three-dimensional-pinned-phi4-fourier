import SlabHeat3D.M4SymbolFourier

/-!
# M4: le:dir-transport, the exact derivative of a realized weight

directional.tex, "Realization of a directional weight" and le:dir-transport. On a marked leg, in the
coordinates `(m_1,p)` in which `B_1(m_1,p)=(-Kp,m_1-Γp)`, the realization of a symbol is the
quadratic form `⟨m_1,Em_1⟩+⟨p,(KE+EK)p⟩/2+2⟨m_1,Õp⟩` (`Õ` the real kernel of `iO`). With `E`
symmetric and `Õ` antisymmetric (midpoint kernels of an even resp. odd real symbol), its
derivative along `B_1` is exactly
`⟨m_1,[K,E]p⟩-⟨p,[K,Õ]p⟩-2⟨p,ẼΓp⟩-2⟨m_1,ÕΓp⟩`, `Ẽ=(KE+EK)/2`: the zeroth order vanishes
identically ("the weight commutes with the rotation"), only commutators with `K` remain in the
interior, and the friction terms are confined to the face band.
-/

namespace SlabHeat3D
open Matrix
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The realized quadratic form. -/
def realQ (K E O : Matrix I I ℝ) (m p : I → ℝ) : ℝ :=
  m ⬝ᵥ (E *ᵥ m)+p ⬝ᵥ (((1/2:ℝ) • (K*E+E*K)) *ᵥ p)+2*(m ⬝ᵥ (O *ᵥ p))

/-- Its polarization `2Q(y,y')`. -/
def realB (K E O : Matrix I I ℝ) (m p m' p' : I → ℝ) : ℝ :=
  2*(m ⬝ᵥ (E *ᵥ m'))+2*(p ⬝ᵥ (((1/2:ℝ) • (K*E+E*K)) *ᵥ p'))+2*(m ⬝ᵥ (O *ᵥ p'))+2*(m' ⬝ᵥ (O *ᵥ p))

theorem dot_tr (A : Matrix I I ℝ) (u w : I → ℝ) : u ⬝ᵥ (A *ᵥ w)=w ⬝ᵥ (Aᵀ *ᵥ u) := by
  rw [dotProduct_mulVec,mulVec_transpose,dotProduct_comm]

theorem dot_sym {A : Matrix I I ℝ} (hA : Aᵀ=A) (u w : I → ℝ) : u ⬝ᵥ (A *ᵥ w)=w ⬝ᵥ (A *ᵥ u) := by
  rw [dot_tr,hA]

theorem dot_antisym {A : Matrix I I ℝ} (hA : Aᵀ=-A) (u : I → ℝ) : u ⬝ᵥ (A *ᵥ u)=0 := by
  have h := dot_tr A u u
  rw [hA,neg_mulVec,dotProduct_neg] at h
  linarith

/-- **The derivative of the realized weight along `B_1`.** For `K,E` symmetric, `O` antisymmetric
and `Γ` any matrix, `2Q(y,B_1y)` with `B_1(m,p)=(-Kp,m-Γp)` equals
`⟨m,[K,E]p⟩-⟨p,[K,O]p⟩-2⟨p,ẼΓp⟩-2⟨m,OΓp⟩`. -/
theorem realQ_deriv {K E O G : Matrix I I ℝ} (hK : Kᵀ=K) (hE : Eᵀ=E) (hO : Oᵀ=-O) (m p : I → ℝ) :
    realB K E O m p (-(K *ᵥ p)) (m-G *ᵥ p)=
      m ⬝ᵥ ((K*E-E*K) *ᵥ p)-p ⬝ᵥ ((K*O-O*K) *ᵥ p)-
        2*(p ⬝ᵥ (((1/2:ℝ) • (K*E+E*K)) *ᵥ (G *ᵥ p)))-2*(m ⬝ᵥ (O *ᵥ (G *ᵥ p))) := by
  have hE' : ((1/2:ℝ) • (K*E+E*K))ᵀ=(1/2:ℝ) • (K*E+E*K) := by
    rw [transpose_smul,transpose_add,transpose_mul,transpose_mul,hK,hE,add_comm]
  have e1 : m ⬝ᵥ (E *ᵥ -(K *ᵥ p))=-(m ⬝ᵥ ((E*K) *ᵥ p)) := by
    rw [mulVec_neg,dotProduct_neg,mulVec_mulVec]
  have e2 : p ⬝ᵥ (((1/2:ℝ) • (K*E+E*K)) *ᵥ (m-G *ᵥ p))=
      (1/2:ℝ)*(m ⬝ᵥ ((K*E) *ᵥ p)+m ⬝ᵥ ((E*K) *ᵥ p))-p ⬝ᵥ (((1/2:ℝ) • (K*E+E*K)) *ᵥ (G *ᵥ p)) := by
    rw [mulVec_sub,dotProduct_sub,dot_sym hE' p m,smul_mulVec,dotProduct_smul,smul_eq_mul,add_mulVec,
      dotProduct_add]
  have e3 : m ⬝ᵥ (O *ᵥ (m-G *ᵥ p))=-(m ⬝ᵥ (O *ᵥ (G *ᵥ p))) := by
    rw [mulVec_sub,dotProduct_sub,dot_antisym hO]; ring
  have kp : (K *ᵥ p) ⬝ᵥ (O *ᵥ p)=p ⬝ᵥ ((K*O) *ᵥ p) := by
    rw [dotProduct_comm,← dot_sym hK p (O *ᵥ p),mulVec_mulVec]
  have e4 : (-(K *ᵥ p)) ⬝ᵥ (O *ᵥ p)=-(p ⬝ᵥ ((K*O) *ᵥ p)) := by rw [neg_dotProduct,kp]
  have e5 : p ⬝ᵥ ((O*K) *ᵥ p)=-(p ⬝ᵥ ((K*O) *ᵥ p)) := by
    rw [← mulVec_mulVec,dot_tr O p (K *ᵥ p),hO,neg_mulVec,dotProduct_neg,kp]
  unfold realB
  rw [e1,e2,e3,e4,sub_mulVec,dotProduct_sub,sub_mulVec,dotProduct_sub,e5]
  ring

end
end SlabHeat3D
