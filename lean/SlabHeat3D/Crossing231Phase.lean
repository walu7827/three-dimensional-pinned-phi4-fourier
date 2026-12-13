import SlabHeat3D.Crossing231Ends
import SlabHeat3D.Crossing231Energy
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
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

open PacketTopology
open scoped ComplexConjugate

local notation "L" => Fin n × Face M

def link231 (x : I → ℂ) := (fun b => conj (plus229 x b)) ⬝ᵥ jump229 x

theorem link_error231 (x : I → ℂ) (e : ℂ) (hx : cLength x=1) :
    ‖link231 x-conj (1+e)*(e-1)*(cMass (lo231 x):ℂ)‖≤
      (2+‖1+e‖)*cLength (hi231 x-e • lo231 x) := by
  let y := lo231 x
  let z := hi231 x-e • y
  let a := fun b => conj (z b)
  let d := fun b => conj (1+e)*conj (y b)
  have h : link231 x-conj (1+e)*(e-1)*(cMass y:ℂ)=a ⬝ᵥ jump229 x+d ⬝ᵥ z := by
    have m : (cMass y:ℂ)=∑ b,conj (y b)*y b := by
      simp only [cMass,Complex.ofReal_sum,Complex.ofReal_pow,Complex.conj_mul']
    rw [m,link231]
    simp only [dotProduct,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro b _
    simp only [a,d,z,y,hi231,lo231,plus229,jump229,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,map_sub,map_mul,map_add,map_one]
    ring
  have u : cLength a=cLength z := by simp [cLength,cMass,a]
  have v : cLength d≤‖1+e‖ := by
    change cLength (conj (1+e) • (fun b => conj (y b)))≤_
    rw [coeff_smul,Complex.norm_conj]
    have t : cLength (fun b => conj (y b))≤1 := by
      simpa only [cLength,cMass,Complex.norm_conj,y] using (lo_bound231 x).trans_eq hx
    exact mul_le_of_le_one_right (norm_nonneg _) t
  change ‖link231 x-conj (1+e)*(e-1)*(cMass y:ℂ)‖≤(2+‖1+e‖)*cLength z
  rw [h,add_mul,mul_comm 2]
  refine (norm_add_le _ _).trans (add_le_add ((dot231 _ _).trans ?_)
    ((dot231 _ _).trans (mul_le_mul_of_nonneg_right v (coeff_nonneg _))))
  rw [u]
  exact mul_le_mul_of_nonneg_left (by simpa [hx] using (ends231 x).2) (coeff_nonneg _)

theorem bond_wave231 (x : I → ℂ) (p q : ℂ) :
    bond229 (fun i => conj ((p • x) i)) (q • x)=(-1/2*conj p*q)*link231 x := by
  simp only [bond229,link231,dotProduct,mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [plus229,jump229,Pi.smul_apply,smul_eq_mul,map_mul,map_add]
  ring

end
end SlabHeat3D
