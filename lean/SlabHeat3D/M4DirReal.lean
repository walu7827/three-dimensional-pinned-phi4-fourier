import SlabHeat3D.M4SymbolReal

/-!
# M4: the realization matrix of a directional weight in energy coordinates

directional.tex, "Realization of a directional weight": `A_a` is "the bounded self-adjoint one-leg
matrix with quadratic form `⟨m_1,E_nm_1⟩+⟨p,(K_HE_n+E_nK_H)p⟩/2+2Re⟨m_1,iO_np⟩`". In the Lean energy
coordinates `y=(m,p)` with `m_1=Um`, `U²=K_H`, this is the symmetric block matrix
`[[UEU,UÕ],[-ÕU,Ẽ]]` (`realMat`, `realMat_form`), and its derivative along the one-leg generator
`B_1=(energyDriftMatrix U)ᵀ` is the exact identity of `realQ_deriv` (`realMat_deriv`).
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The realization matrix. -/
def realMat (U E O : Matrix I I ℝ) : Matrix J J ℝ :=
  fromBlocks (U*E*U) (U*O) (-(O*U)) ((1/2:ℝ) • (U*U*E+E*(U*U)))

theorem realMat_transpose {U E O : Matrix I I ℝ} (hU : Uᵀ=U) (hE : Eᵀ=E) (hO : Oᵀ=-O) :
    (realMat U E O)ᵀ=realMat U E O := by
  rw [realMat,fromBlocks_transpose]
  congr 1
  · rw [transpose_mul,transpose_mul,hU,hE,Matrix.mul_assoc]
  · rw [transpose_neg,transpose_mul,hU,hO,mul_neg]; exact neg_neg _
  · rw [transpose_mul,hU,hO,neg_mul]
  · rw [transpose_smul,transpose_add,transpose_mul,transpose_mul,transpose_mul,hU,hE,add_comm]
    simp only [transpose_mul,hU]

omit [NeZero M] in
theorem split_vec (y : J → ℝ) : y=Sum.elim (fun i => y (Sum.inl i)) (fun i => y (Sum.inr i)) := by
  funext k; cases k <;> rfl

/-- The quadratic form of `realMat` is the realized form at `m_1=Um`. -/
theorem realMat_form {U E O : Matrix I I ℝ} (hU : Uᵀ=U) (hO : Oᵀ=-O) (y : J → ℝ) :
    y ⬝ᵥ (realMat U E O *ᵥ y)=
      realQ (U*U) E O (U *ᵥ fun i => y (Sum.inl i)) (fun i => y (Sum.inr i)) := by
  set m : I → ℝ := fun i => y (Sum.inl i)
  set p : I → ℝ := fun i => y (Sum.inr i)
  rw [split_vec y,realMat,fromBlocks_mulVec,sumElim_dotProduct_sumElim]
  change m ⬝ᵥ ((U*E*U) *ᵥ m+(U*O) *ᵥ p)+p ⬝ᵥ ((-(O*U)) *ᵥ m+((1/2:ℝ) • (U*U*E+E*(U*U))) *ᵥ p)=_
  simp only [realQ]
  have h1 : m ⬝ᵥ ((U*E*U) *ᵥ m)=(U *ᵥ m) ⬝ᵥ (E *ᵥ (U *ᵥ m)) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dot_sym hU]
    rw [dotProduct_comm]
  have h2 : m ⬝ᵥ ((U*O) *ᵥ p)=(U *ᵥ m) ⬝ᵥ (O *ᵥ p) := by
    rw [← mulVec_mulVec,dot_sym hU,dotProduct_comm]
  have h3 : p ⬝ᵥ ((-(O*U)) *ᵥ m)=(U *ᵥ m) ⬝ᵥ (O *ᵥ p) := by
    rw [neg_mulVec,dotProduct_neg,← mulVec_mulVec,dot_tr O p,hO,neg_mulVec,dotProduct_neg,neg_neg,
      dotProduct_comm]
  rw [dotProduct_add,dotProduct_add,h1,h2,h3]
  simp only [m,p]; ring

/-- The bilinear form of `realMat` is half the polarization `realB` at `m_1=Um`. -/
theorem realMat_bil {U E O : Matrix I I ℝ} (hU : Uᵀ=U) (hO : Oᵀ=-O) (y y' : J → ℝ) :
    2*(y ⬝ᵥ (realMat U E O *ᵥ y'))=
      realB (U*U) E O (U *ᵥ fun i => y (Sum.inl i)) (fun i => y (Sum.inr i))
        (U *ᵥ fun i => y' (Sum.inl i)) (fun i => y' (Sum.inr i)) := by
  set m : I → ℝ := fun i => y (Sum.inl i)
  set p : I → ℝ := fun i => y (Sum.inr i)
  set m' : I → ℝ := fun i => y' (Sum.inl i)
  set p' : I → ℝ := fun i => y' (Sum.inr i)
  rw [split_vec y,split_vec y',realMat,fromBlocks_mulVec,sumElim_dotProduct_sumElim]
  change 2*(m ⬝ᵥ ((U*E*U) *ᵥ m'+(U*O) *ᵥ p')+p ⬝ᵥ ((-(O*U)) *ᵥ m'+((1/2:ℝ) • (U*U*E+E*(U*U))) *ᵥ p'))=_
  simp only [realB]
  have h1 : m ⬝ᵥ ((U*E*U) *ᵥ m')=(U *ᵥ m) ⬝ᵥ (E *ᵥ (U *ᵥ m')) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dot_sym hU]
    rw [dotProduct_comm]
  have h2 : m ⬝ᵥ ((U*O) *ᵥ p')=(U *ᵥ m) ⬝ᵥ (O *ᵥ p') := by
    rw [← mulVec_mulVec,dot_sym hU,dotProduct_comm]
  have h3 : p ⬝ᵥ ((-(O*U)) *ᵥ m')=(U *ᵥ m') ⬝ᵥ (O *ᵥ p) := by
    rw [neg_mulVec,dotProduct_neg,← mulVec_mulVec,dot_tr O p,hO,neg_mulVec,dotProduct_neg,neg_neg,
      dotProduct_comm]
  rw [dotProduct_add,dotProduct_add,h1,h2,h3]
  ring

/-- **The derivative of the realized weight along the one-leg generator.** With
`B_1=(energyDriftMatrix U)ᵀ`, `K=U²`, `m_1=Um` and `Γ` the face friction,
`2⟨B_1y,A_ay⟩=⟨m_1,[K,E]p⟩-⟨p,[K,Õ]p⟩-2⟨p,ẼΓp⟩-2⟨m_1,ÕΓp⟩`. -/
theorem realMat_deriv {U E O : Matrix I I ℝ} (hU : Uᵀ=U) (hE : Eᵀ=E) (hO : Oᵀ=-O) (y : J → ℝ) :
    2*(((energyDriftMatrix U)ᵀ *ᵥ y) ⬝ᵥ (realMat U E O *ᵥ y))=
      (U *ᵥ fun i => y (Sum.inl i)) ⬝ᵥ ((U*U*E-E*(U*U)) *ᵥ fun i => y (Sum.inr i))-
        (fun i => y (Sum.inr i)) ⬝ᵥ ((U*U*O-O*(U*U)) *ᵥ fun i => y (Sum.inr i))-
        2*((fun i => y (Sum.inr i)) ⬝ᵥ (((1/2:ℝ) • (U*U*E+E*(U*U))) *ᵥ
          (diagonal friction *ᵥ fun i => y (Sum.inr i))))-
        2*((U *ᵥ fun i => y (Sum.inl i)) ⬝ᵥ (O *ᵥ (diagonal friction *ᵥ fun i => y (Sum.inr i)))) := by
  have hA := realMat_transpose hU hE hO
  rw [dot_sym hA,realMat_bil hU hO]
  obtain ⟨d1,d2⟩ := driftTU_apply U hU y
  have e1 : (U *ᵥ fun i => ((energyDriftMatrix U)ᵀ *ᵥ y) (Sum.inl i))=-((U*U) *ᵥ fun i => y (Sum.inr i)) := by
    rw [d1,mulVec_neg,mulVec_mulVec]
  have e2 : (fun i => ((energyDriftMatrix U)ᵀ *ᵥ y) (Sum.inr i))=
      (U *ᵥ fun i => y (Sum.inl i))-diagonal friction *ᵥ fun i => y (Sum.inr i) := by
    rw [d2]; congr 1; funext i; rw [mulVec_diagonal]
  have hK : (U*U)ᵀ=U*U := by rw [transpose_mul,hU]
  rw [e1,e2,realQ_deriv hK hE hO]

end
end SlabHeat3D
