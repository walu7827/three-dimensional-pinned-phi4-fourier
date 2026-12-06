import SlabHeat3D.Return198Physical
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
local notation "J" => SlabCoord S

variable {k : ℕ}
local notation "P" => Equiv.Perm (Fin (k+3))

open Classical

/-- The symmetric output with a specified order of input labels.
The multiplicity of (195) is applied separately. -/
def return197 (B : Mat) (b : Bool) (σ : P) :
    ComplexSlots J (k+3) →ₗ[ℂ] ComplexSlots J (k+1) where
  toFun X := symSlots (send197 B b (triple197 B σ X))
  map_add' X Y := by
    funext v
    simp only [symSlots,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Function.comp_apply,send197,
      triple197,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c X := by
    change symSlots _=c • symSlots _
    rw [←sym_slots_smul]
    congr 1
    funext v
    simp only [send197,triple197,Pi.smul_apply,smul_eq_mul,mul_sum]
    iterate 4 apply sum_congr rfl; intro _ _
    ring

def permWeight197 (k : ℕ) : ℂ := (((k+3).factorial:ℝ)⁻¹:ℝ)

def newest197 (k : ℕ) : Finset (Equiv.Perm (Fin (k+3))) :=
  univ.filter (fun σ => ¬hasOld197 σ)

variable {ι : Type} [Fintype ι]

def kept197 (B : Mat) (b : Bool) (Y : ι → ComplexSlots J (k+3)) :=
  permWeight197 k • ∑ t,∑ σ ∈ newest197 k,return197 B b σ (Y t)

theorem perm_sum197 (B : Mat) (b : Bool) (X : ComplexSlots J (k+3)) :
    return197 B b (Equiv.refl _) (symSlots X)=
      permWeight197 k • ∑ σ : P,return197 B b σ X := by
  rw [symSlots,map_smul,map_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (k+3)))) (fun σ => return197 B b σ X)

theorem discard_eq197 (B : Mat) (b : Bool) (Y : ι → ComplexSlots J (k+3)) :
    return197 B b (Equiv.refl _) (symSlots (∑ t,Y t))-kept197 B b Y=
      permWeight197 k • ∑ t,∑ σ ∈ univ.filter (fun σ : P => hasOld197 σ),return197 B b σ (Y t) := by
  rw [sym_slots_sum,map_sum]
  simp_rw [perm_sum197]
  rw [←Finset.smul_sum,kept197,←smul_sub,←sum_sub_distrib]
  congr 1
  apply sum_congr rfl; intro t _
  exact sub_eq_of_eq_add (sum_filter_add_sum_filter_not univ hasOld197 (fun σ => return197 B b σ (Y t))).symm

end
end SlabHeat3D.EulerSum
