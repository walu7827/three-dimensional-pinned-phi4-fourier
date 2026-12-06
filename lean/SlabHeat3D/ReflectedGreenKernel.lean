import SlabHeat3D.ReflectedTransfer
namespace SlabHeat3D
open Matrix Complex
open scoped Matrix BigOperators
noncomputable section
variable {n : ℕ}
local notation "L" => Fin (n+1)

def transferCofactor (n : ℕ) (a : ℕ → ℂ) (b : ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun l j => reflectedColumn (leftTransfer a b) n j.val (l.val+1)

theorem transfer_cofactor_corner (a : ℕ → ℂ) (b : ℂ) :
    transferCofactor n a b 0 (Fin.last n)=1 := by
  simp [transferCofactor,reflectedColumn,leftTransfer]

theorem transfer_cofactor_equation {W : Matrix L L ℂ} (a : ℕ → ℂ) (b : ℂ)
    (sym : ∀ r,r≤n → a (n-r)=a r)
    (row : ∀ (q : L → ℂ) (l : L),(W *ᵥ q) l=a l.val*q l-leftTrace b q l-rightTrace b q l) :
    W*transferCofactor n a b=transferDenominator a b n • (1:Matrix L L ℂ) := by
  let J := transferCofactor n a b
  ext l j
  let u := leftTransfer a b
  let c := reflectedColumn u n j.val
  have hj : j.val≤n := Nat.le_of_lt_succ j.isLt
  obtain ⟨left,right⟩ := reflected_column_ghosts a b hj
  have hl (r : L) : leftTrace b (J.col j) r=c r.val := by
    induction r using Fin.cases with
    | zero => exact left.symm
    | succ r => rfl
  have hr (r : L) : rightTrace b (J.col j) r=c (r.val+2) := by
    induction r using Fin.lastCases with
    | last => simp only [rightTrace,Fin.lastCases_last,Fin.val_last]; exact right.symm
    | cast r => simp only [rightTrace,Fin.lastCases_castSucc]; rfl
  change (W *ᵥ J.col j) l=_
  rw [row,hl,hr]
  change a l.val*c (l.val+1)-c l.val-c (l.val+2)=_
  rw [reflected_column_jump a b hj (Nat.le_of_lt_succ l.isLt) sym]
  by_cases h : l=j
  · subst l; simp
  · have h' : l.val≠j.val := fun e => h (Fin.ext e)
    simp [h,h']

/-- The explicit product is a true inverse entry. Nonvanishing of its
Wronskian follows from invertibility and the corner cofactor one. -/
theorem mirror_green_inverse {W : Matrix L L ℂ} (hu : IsUnit W) (a : ℕ → ℂ) (b : ℂ)
    (sym : ∀ r,r≤n → a (n-r)=a r)
    (row : ∀ (q : L → ℂ) (l : L),(W *ᵥ q) l=a l.val*q l-leftTrace b q l-rightTrace b q l) :
    transferDenominator a b n≠0 ∧ ∀ i j : L, W⁻¹ i j=
      transferCofactor n a b i j/transferDenominator a b n := by
  let J := transferCofactor n a b
  let D := transferDenominator a b n
  have prod : W*J=D • (1:Matrix L L ℂ) := transfer_cofactor_equation a b sym row
  have gj : J=D • W⁻¹ := by
    have e := congrArg (fun T : Matrix L L ℂ => W⁻¹*T) prod
    simpa only [Matrix.nonsing_inv_mul_cancel_left W J (W.isUnit_iff_isUnit_det.mp hu),Matrix.mul_smul,Matrix.mul_one] using e
  have nz : D≠0 := by
    intro z; rw [z,zero_smul] at gj
    have c := congrArg (fun T : Matrix L L ℂ => T 0 (Fin.last n)) gj
    change transferCofactor n a b 0 (Fin.last n)=0 at c
    rw [transfer_cofactor_corner] at c; exact one_ne_zero c
  refine ⟨nz,?_⟩; intro i j
  apply (eq_div_iff nz).mpr
  have h := congrArg (fun T : Matrix L L ℂ => T i j) gj
  change J i j=D*W⁻¹ i j at h
  exact (mul_comm _ _).trans h.symm

theorem transfer_cofactor_product (a : ℕ → ℂ) (b : ℂ) (i j : L) :
    let u := leftTransfer a b
    transferCofactor n a b i j=u (min i.val j.val+1)*u (n-max i.val j.val+1) := by
  intro u
  by_cases h : i.val≤j.val
  · simp [transferCofactor,reflectedColumn,h,u]
  · have g := le_of_lt (lt_of_not_ge h)
    simp [transferCofactor,reflectedColumn,h,min_eq_right g,max_eq_left g,u,
      show n+2-(i.val+1)=n-i.val+1 by have hi := i.isLt; omega]

end
end SlabHeat3D
