import SlabHeat3D.Birth215Flow
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix I I ℝ
variable {k : ℕ} {R : ℝ}
local notation "T" => ComplexSlots J (k+1)
local notation "L" => ComplexSlots J (k+3)

theorem exp_cont215 (D : G) : Continuous (fun t : ℝ => NormedSpace.exp (t • D)) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const' D t).continuousAt

theorem tensor_cont215 (D : G) {x : ℝ → ComplexSlots J k} (c : Continuous x) :
    Continuous (fun t : ℝ => tensor214 (NormedSpace.exp (t • D)) (x t)) := by
  have g (i j : J) : Continuous (fun t : ℝ => NormedSpace.exp (t • D) i j) :=
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous).comp (exp_cont215 D)
  apply continuous_pi; intro u
  exact continuous_finset_sum _ fun b _ =>
    (Complex.continuous_ofReal.comp (continuous_finset_prod _ fun i _ => g (u i) (b i))).mul
      ((continuous_apply b).comp c)

theorem raw_cont215 (B : Mat) {x : ℝ → T} (c : Continuous x) :
    Continuous (fun t => rawRise B (x t)) := by
  apply continuous_pi; intro u
  simp only [rawRise,Finset.sum_apply,attachThree,attachLeg,complexMomentumSlice]
  apply continuous_finset_sum; intro i _
  exact continuous_const.mul (continuous_const.mul
    (continuous_const.mul ((continuous_apply _).comp c)))

private theorem attach215 (D : G) (a : J → ℝ) (x : ComplexSlots J k) :
    tensor214 D (attachLeg a x)=attachLeg (D *ᵥ a) (tensor214 D x) := by
  funext v
  obtain ⟨i,w,rfl⟩ : ∃ i w,v=slotCons i w := ⟨_,_,(cons_tail_eta v).symm⟩
  rw [tensor214,sum_slot_head]
  simp only [attachLeg,slot_head_cons,slot_tail_cons,tensor_entry_cons,Complex.ofReal_mul,
    Matrix.mulVec,dotProduct,Complex.ofReal_sum,tensor214]
  rw [sum_mul]
  apply sum_congr rfl; intro j _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ac_rfl

theorem tensor_sum215 {Z : Type} [Fintype Z] (D : G) (x : Z → ComplexSlots J k) :
    tensor214 D (∑ z,x z)=∑ z,tensor214 D (x z) := by
  funext u
  simp only [tensor214,Finset.sum_apply,mul_sum]
  exact sum_comm

theorem tensor_raw215 (B : Mat) (D : G) (x : T) :
    tensor214 D (rawRise B x)=
      ∑ i,attachThree (D *ᵥ energyPositionRow B i) (tensor214 D (complexMomentumSlice x i)) := by
  simp only [rawRise,tensor_sum215,attachThree,attach215]

theorem tensor_smul215 (D : G) (z : ℂ) (x : ComplexSlots J k) :
    tensor214 D (z • x)=z • tensor214 D x := by
  funext u
  simp only [tensor214,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem tensor_symm215 (D : G) (x : ComplexSlots J k) :
    tensor214 D (symSlots x)=symSlots (tensor214 D x) := by
  unfold symSlots
  rw [tensor_smul215,tensor_sum215]
  congr 1
  apply sum_congr rfl; intro p _
  funext u
  simp only [Function.comp_apply,tensor214]
  conv_rhs => rw [←(slotPerm p).sum_comp]
  apply sum_congr rfl; intro j _
  rw [show tensorEntry D (slotPerm p u) (slotPerm p j)=tensorEntry D u j from
    Equiv.prod_comp p (fun i => D (u i) (j i))]

def symMap215 : ComplexSlots J k →L[ℂ] ComplexSlots J k :=
  LinearMap.toContinuousLinearMap {
    toFun := symSlots
    map_add' := by
      intro x y
      funext u
      simp only [symSlots,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Function.comp_apply,
        Pi.add_apply,sum_add_distrib,mul_add]
    map_smul' := sym_slots_smul }

end
end SlabHeat3D.EulerSum
