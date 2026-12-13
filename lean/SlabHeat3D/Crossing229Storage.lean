import SlabHeat3D.HartreeSlab
import SlabHeat3D.MeanSectionCurrent
import SlabHeat3D.TrajectoryGenerator
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

def weight229 (i : Fin (n+1)) : ℝ := 1/2-(i.val:ℝ)/n
def spring229 (e : SlabBond n M) : ℝ :=
  (weight229 (slabBondEnds e).1.1+weight229 (slabBondEnds e).2.1)/2

/-- Twice the polarized storage, with the actual inhomogeneous pin
ν²+3εC on each layer and one half of each incident spring at each end. -/
def potential229 (ν ε : ℝ) (C q p : Field n M) :=
  (∑ i : I,weight229 i.1*(ν^2+3*ε*C i)*q i*p i)+
    ∑ e : SlabBond n M,spring229 e*(slabIncidence *ᵥ q) e*(slabIncidence *ᵥ p) e

def storage229 (ν ε : ℝ) (C q p : Field n M) :=
  ((∑ i : I,weight229 i.1*p i^2)+potential229 ν ε C q q)/2

def flow229 (q p : Field n M) := ∑ j,sectionCurrent 1 q p j

def power229 (p : Field n M) := ∑ i : I,friction i*(weight229 i.1*p i^2)

theorem work229 (ν ε : ℝ) (C q p : Field n M) :
    potential229 ν ε C q p-
      (fun i : I => weight229 i.1*p i) ⬝ᵥ (hartreeMatrix ν 1 ε C *ᵥ q)
        = -flow229 q p/n := by
  let a := fun i : I => weight229 i.1*p i
  have pin (i : I) : weight229 i.1*(ν^2+3*ε*C i)*q i*p i=(ν^2+3*ε*C i)*a i*q i := by
    dsimp [a]; ring
  rw [potential229,hartree_bilinear,one_mul]
  simp_rw [pin]
  rw [add_sub_add_left_eq_sub]
  change _ - (slabIncidence *ᵥ a) ⬝ᵥ (slabIncidence *ᵥ q) = _
  rw [dotProduct,←sum_sub_distrib]
  simp only [slab_incidence_apply,spring229,
    Fintype.sum_sum_type,slabBondEnds]
  have transverse (i j : I) (h : i.1=j.1) :
      (weight229 i.1+weight229 j.1)/2*(q j-q i)*(p j-p i)-
        (a j-a i)*(q j-q i)=0 := by
    dsimp only [a]
    rw [h]
    ring
  have tr (i : I) (f : Face M) := transverse i (i.1,f) rfl
  dsimp only at tr
  simp only [tr,sum_const_zero,add_zero]
  rw [Fintype.sum_prod_type]
  simp only [flow229,sectionCurrent,a,sum_div,←sum_neg_distrib]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
  simp only [weight229,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  ring

theorem power_ports229 (hn : 0<n) (p : Field n M) :
    power229 p=((∑ a,p (left a)^2)-(∑ a,p (right a)^2))/2 := by
  have h : (n:ℝ)≠0 := by positivity
  simp only [power229,sum_friction,left,right,weight229,Fin.val_zero,Fin.val_last,
    Nat.cast_zero,zero_div,sub_zero,div_self h,←mul_sum]
  ring

end
end SlabHeat3D
