import SlabHeat3D.SlabGreenComparison
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ}
local notation "I" => Site n M

def endDepth (l : Fin (n+1)) := min l.val (n-l.val)
def endWeight (α : ℝ) (i : I) := Real.exp (-α*(endDepth i.1:ℝ))
def barrierMass (ν g α : ℝ) := ν^2-2*g*(Real.exp α-1)

theorem end_weight_pos (α : ℝ) (i : I) : 0<endWeight α i := Real.exp_pos _
@[simp] theorem end_weight_left (α : ℝ) (a : Face M) : endWeight α (left (n:=n) a)=1 := by
  simp [endWeight,endDepth,left]
@[simp] theorem end_weight_right (α : ℝ) (a : Face M) : endWeight α (right (n:=n) a)=1 := by
  simp [endWeight,endDepth,right]

private theorem depth_step (l : Fin (n+1)) :
    endDepth (l+1)≤endDepth l+1 ∧ endDepth l≤endDepth (l+1)+1 := by
  induction l using Fin.lastCases with
  | last =>
    rw [show Fin.last n+1=0 from (finRotate_succ_apply _).symm.trans finRotate_last]
    simp [endDepth]
  | cast j =>
    rw [show j.castSucc+1=j.succ from (finRotate_succ_apply _).symm.trans (finRotate_of_lt j.isLt)]
    simp only [endDepth,Fin.val_castSucc,Fin.val_succ]; omega

private theorem compare_weight {α : ℝ} (ha : 0≤α) (i j : I) (h : endDepth i.1≤endDepth j.1+1) :
    endWeight α j≤Real.exp α*endWeight α i := by
  rw [endWeight,endWeight,←Real.exp_add,Real.exp_le_exp]
  have b : (endDepth i.1:ℝ)≤endDepth j.1+1 := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_left b ha]

variable [NeZero M]

/-- Only the two normal bonds vary on this barrier. -/
theorem torus_depth_barrier {ν g ε α : ℝ} (hg : 0≤g) (hε : 0≤ε) (ha : 0≤α)
    {v : Field n M} (hv : ∀ i,0≤v i) (i : I) :
    barrierMass ν g α*endWeight α i≤(torusHartree ν g ε v *ᵥ endWeight α) i := by
  let w := endWeight (n:=n) (M:=M) α
  let N := normalUnit n M
  have p : w (i+N)≤Real.exp α*w i := compare_weight ha _ _ (depth_step i.1).2
  have m : w (i-N)≤Real.exp α*w i := by
    apply compare_weight ha
    have b := (depth_step (i.1-1)).1
    simpa only [sub_add_cancel] using b
  have fy : cycleDifference (yUnit n M) w i=0 := by simp [cycleDifference,w,endWeight,yUnit]
  have fz : cycleDifference (zUnit n M) w i=0 := by simp [cycleDifference,w,endWeight,zUnit]
  rw [torus_hartree_stencil]
  change _≤(ν^2+3*ε*v i)*w i+g*(cycleDifference N w i+cycleDifference (yUnit n M) w i+cycleDifference (zUnit n M) w i)
  rw [fy,fz,add_zero,add_zero]; unfold cycleDifference
  change (ν^2-2*g*(Real.exp α-1))*w i≤_
  nlinarith only [mul_le_mul_of_nonneg_left p hg,mul_le_mul_of_nonneg_left m hg,
    mul_nonneg (mul_nonneg hε (hv i)) (end_weight_pos α i).le]

theorem physical_depth_barrier {ν g ε α : ℝ} (hg : 0≤g) (hε : 0≤ε) (ha : 0≤α)
    {v : Field n M} (hv : ∀ i,0≤v i) (i : I) :
    barrierMass ν g α*endWeight α i≤(hartreeMatrix ν g ε v *ᵥ endWeight α) i := by
  have eq : closingIncidence *ᵥ endWeight (n:=n) (M:=M) α=0 := by
    funext a; simp [closing_incidence_action]
  have h := torus_depth_barrier (ν:=ν) hg hε ha hv i
  simpa only [torusHartree,add_mulVec,smul_mulVec,←mulVec_mulVec,eq,mulVec_zero,smul_zero,add_zero] using h

theorem physical_green_weighted {ν g ε α : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (ha : 0≤α)
    (hd : 0<barrierMass ν g α) {v : Field n M} (hv : ∀ i,0≤v i) (i : I) :
    (∑ j,(hartreeMatrix ν g ε v)⁻¹ i j*endWeight α j)≤endWeight α i/barrierMass ν g α :=
  green_barrier_bound (physical_hartree_posDef hν hg hε hv) (physical_green_nonnegative hν hg hε hv)
    hd _ (physical_depth_barrier hg hε ha hv) i

theorem torus_green_row_sum {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {v : Field n M} (hv : ∀ i,0≤v i) (i : I) : (∑ j,(torusHartree ν g ε v)⁻¹ i j)≤1/ν^2 := by
  have hd : 0<barrierMass ν g 0 := by simp [barrierMass]; positivity
  have h := green_barrier_bound (torus_hartree_posDef hν hg hε hv) (torus_green_nonnegative hν hg hε hv)
    hd _ (torus_depth_barrier hg hε (le_refl (0:ℝ)) hv) i
  simpa [endWeight,barrierMass,mulVec,dotProduct] using h

theorem torus_green_entry_le {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {v : Field n M} (hv : ∀ i,0≤v i) (i j : I) : (torusHartree ν g ε v)⁻¹ i j≤1/ν^2 :=
  (Finset.single_le_sum (fun k (_ : k∈Finset.univ) => torus_green_nonnegative hν hg hε hv i k)
    (Finset.mem_univ j)).trans (torus_green_row_sum hν hg hε hv i)

end
end SlabHeat3D
