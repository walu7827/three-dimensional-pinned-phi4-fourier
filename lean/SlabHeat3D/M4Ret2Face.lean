import SlabHeat3D.M4Ret2CorrT

/-!
# M4, le:dir-return second line: a face-localized change of the weight inside the kernel

The boundary correction `H_b` of eq:dir-S is a finite sum of forms `P^TΓQ` with the face projector `Γ`
in the middle (`dir_boundary_u`). Inside the kernel the cube difference is linear in
`L-L_0=XΓW`, and a Hadamard product `(XΓW)∘W'` paired with `u,v` splits over face sites `f`:
`|⟨u,((XΓW)∘W')v⟩|≤c_{W'}\sqrt{∑_xw_xu_x^2}\sqrt{c_W∑v^2}`, `w_x=∑_fγ_f^2X_{xf}^2` (`had_face`).
So only a face-weighted norm of the left vector survives, which is the face band of the paper.
-/

namespace SlabHeat3D
open Finset Matrix

/-- **A face-localized Hadamard pairing.** -/
theorem had_face {I K : Type*} [Fintype I] [Fintype K] (X : Matrix I K ℝ) (γ : K → ℝ) (W : Matrix K I ℝ)
    (W' : Matrix I I ℝ) {cW cW' : ℝ} (hW : ∀ y,∑ f,W f y^2 ≤ cW) (hW'0 : 0 ≤ cW')
    (hW' : ∀ a b : I → ℝ,|∑ x,∑ y,a x*W' x y*b y| ≤ cW'*Real.sqrt (∑ x,a x^2)*Real.sqrt (∑ y,b y^2))
    (u v : I → ℝ) :
    |∑ x,∑ y,u x*(∑ f,X x f*γ f*W f y)*W' x y*v y| ≤
      cW'*Real.sqrt (∑ x,(∑ f,γ f^2*X x f^2)*u x^2)*Real.sqrt (cW*∑ y,v y^2) := by
  set a : K → I → ℝ := fun f x => u x*(X x f*γ f)
  set b : K → I → ℝ := fun f y => W f y*v y
  have e : ∑ x,∑ y,u x*(∑ f,X x f*γ f*W f y)*W' x y*v y=∑ f,∑ x,∑ y,a f x*W' x y*b f y := by
    have h1 : ∀ x y,u x*(∑ f,X x f*γ f*W f y)*W' x y*v y=∑ f,a f x*W' x y*b f y := fun x y => by
      simp only [a,b,mul_sum,sum_mul]; exact sum_congr rfl fun f _ => by ring
    simp only [h1]
    have h2 : ∀ x,∑ y,∑ f,a f x*W' x y*b f y=∑ f,∑ y,a f x*W' x y*b f y := fun x => Finset.sum_comm
    simp only [h2]
    exact Finset.sum_comm
  rw [e]
  have hA : ∑ f,∑ x,a f x^2=∑ x,(∑ f,γ f^2*X x f^2)*u x^2 := by
    simp only [a,sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun f _ => by ring
  have hB : ∑ f,∑ y,b f y^2 ≤ cW*∑ y,v y^2 := by
    simp only [b]; rw [sum_comm,mul_sum]
    refine sum_le_sum fun y _ => ?_
    have : ∑ f,(W f y*v y)^2=(∑ f,W f y^2)*v y^2 := by rw [sum_mul]; exact sum_congr rfl fun f _ => by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (hW y) (sq_nonneg _)
  calc |∑ f,∑ x,∑ y,a f x*W' x y*b f y| ≤ ∑ f,|∑ x,∑ y,a f x*W' x y*b f y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ f,cW'*(Real.sqrt (∑ x,a f x^2)*Real.sqrt (∑ y,b f y^2)) :=
        sum_le_sum fun f _ => (hW' (a f) (b f)).trans_eq (by ring)
    _=cW'*∑ f,Real.sqrt (∑ x,a f x^2)*Real.sqrt (∑ y,b f y^2) := by rw [mul_sum]
    _ ≤ cW'*(Real.sqrt (∑ f,∑ x,a f x^2)*Real.sqrt (∑ f,∑ y,b f y^2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hW'0
        set A : K → ℝ := fun f => ∑ x,a f x^2
        set Bb : K → ℝ := fun f => ∑ y,b f y^2
        have hA0 : ∀ f,0 ≤ A f := fun f => sum_nonneg fun _ _ => sq_nonneg _
        have hB0 : ∀ f,0 ≤ Bb f := fun f => sum_nonneg fun _ _ => sq_nonneg _
        have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun f => Real.sqrt (A f)) (fun f => Real.sqrt (Bb f))
        simp only [Real.sq_sqrt (hA0 _),Real.sq_sqrt (hB0 _)] at cs
        rw [← Real.sqrt_mul (sum_nonneg fun f _ => hA0 f)]
        exact Real.le_sqrt_of_sq_le cs
    _ ≤ _ := by
        rw [hA,mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)) hW'0

end SlabHeat3D
