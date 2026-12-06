import SlabHeat3D.Double148Tensor
import SlabHeat3D.Double148Integral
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

local notation "Edge" => S → S → ℂ
local notation "Rows" => S → J → ℂ
local notation "Board" => Bool → S
local notation "Six" => Fin 6 → J

theorem contract148_additive {I : Type*} (σ : Equiv.Perm (Fin 6)) (D : Mat)
    (s : Finset I) (X : I → ComplexSlots J 6) :
    contract148 σ D (∑ i ∈ s,X i)=∑ i ∈ s,contract148 σ D (X i) := by
  ext b c
  simp only [contract148,Matrix.of_apply,Finset.sum_apply,Matrix.sum_apply,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  split <;> simp only [sum_const_zero]

theorem contract148_free (σ : Equiv.Perm (Fin 6)) (D : Mat) (P : Edge)
    (F : Fin 6 → Rows) :
    contract148 σ D (∑ f : Board,free148 P F f)=closed148 σ D P F := by
  rw [contract148_additive]
  ext b c
  rw [closed148,open148,Matrix.of_apply,Matrix.sum_apply]
  refine sum_congr rfl fun f _ => ?_
  rw [contract148_sum]
  have e (u : Six) :
      free148 P F f u=P (f false) (f true)*
        ∏ i,F (σ i) (f (place148 (σ i))) (u (σ i)) :=
    congrArg (_ * ·) (Equiv.prod_comp σ (fun i => F i (f (place148 i)) (u i))).symm
  simp only [e,node148,line148,cPair,Function.comp_apply]
  conv_rhs =>
    simp only [mul_assoc]
    simp only [sum_mul]
    simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  have w : tuple148 J σ (b,c,i,j,k,l) ∘ σ= ![b,c,i,j,k,l] := by
    funext m
    simp [tuple148]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,←Function.comp_apply (f:=tuple148 J σ _),w]
  let R₀ := fun m => F (σ m) (f (place148 (σ m)))
  change D i j*D k l*(P (f false) (f true)*
    (R₀ 0 b*(R₀ 1 c*(R₀ 2 i*(R₀ 3 j*(R₀ 4 k*R₀ 5 l))))))=_
  dsimp only [R₀]
  ac_rfl

theorem contract148_labels (σ : Equiv.Perm (Fin 6)) (D : Mat) (V : Root) (A : Mat) (t : ℝ) :
    contract148 σ D (labelledSixth V A t)=
      ∑ v,closed148 σ D (link148 V A t v) (legs148 V A t v) := by
  rw [free148_labels,contract148_additive]
  exact sum_congr rfl fun _ _ => contract148_free _ _ _ _

end
end SlabHeat3D.EulerSum
