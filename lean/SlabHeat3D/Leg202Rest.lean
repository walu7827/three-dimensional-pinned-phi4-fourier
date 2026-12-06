import SlabHeat3D.Invar201Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "G" => Matrix J J ℝ
local notation "P" => propMatrix192

/-- Propagate precisely the slots other than h, with the original
ordering recovered by inserting the untouched coordinate at h. -/
def rest202 (A : Mat) (t : ℝ) (h : Fin (k+1)) (x : X) (v : Fin (k+1) → J) :=
  propagateSlots A t (fun w => x (h.insertNth (v h) w)) (h.removeNth v)

theorem rest_mass202 {t : ℝ} (ht : 0≤t) (h : Fin (k+1)) (x : X) :
    cMass (rest202 U t h x)≤cMass x := by
  unfold cMass
  rw [←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => J) h),
    ←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => J) h) (fun v => ‖x v‖^2),
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_le_sum; intro i _
  change (∑ w,‖rest202 U t h x (h.insertNth i w)‖^2)≤∑ w,‖x (h.insertNth i w)‖^2
  simp only [rest202,Fin.insertNth_apply_same,Fin.removeNth_insertNth]
  exact propagate_contract p zero_le_one a s ht (fun w => x (h.insertNth i w))

theorem rest_sub202 (A : Mat) (t : ℝ) (h : Fin (k+1)) (x y : X) :
    rest202 A t h (x-y)=rest202 A t h x-rest202 A t h y := by
  funext v
  simp only [rest202,propagateSlots,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem leg_sub202 (D : G) (h : Fin (k+1)) (x y : X) :
    leg194 D h (x-y)=leg194 D h x-leg194 D h y := by
  funext v
  simp only [leg194,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem leg_comm202 (A : Mat) (t : ℝ) (D : G) (h : Fin (k+1)) (x : X) :
    rest202 A t h (leg194 D h x)=leg194 D h (rest202 A t h x) := by
  funext v
  obtain ⟨⟨i,w⟩,rfl⟩ := (Fin.insertNthEquiv (fun _ => J) h).surjective v
  change rest202 A t h _ (h.insertNth i w)=leg194 D h _ (h.insertNth i w)
  simp only [rest202,leg194,Fin.insertNth_apply_same,Fin.removeNth_insertNth,
    Fin.update_insertNth,propagateSlots,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

private theorem split202 (A : Mat) (t : ℝ) (D : G) (h : Fin (k+1)) (x : X)
    (v : Fin (k+1) → J) :
    leg194 D h (rest202 A t h x) v=
      ∑ u,((∏ r,if r=h then D (v r) (u r) else coefficientEntry A t (v r) (u r):ℝ):ℂ)*x u := by
  rw [←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => J) h),Fintype.sum_prod_type]
  have e (i : J) : h.removeNth (Function.update v h i)=h.removeNth v := by
    rw [←Fin.insertNth_removeNth,Fin.removeNth_insertNth]
  simp only [leg194,rest202,Function.update_self,e,propagateSlots,mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro w _
  change _=(((∏ r,if r=h then D (v r) (h.insertNth (α:=fun _ => J) i w r) else
    coefficientEntry A t (v r) (h.insertNth (α:=fun _ => J) i w r)):ℝ):ℂ)*x (h.insertNth i w)
  rw [Fin.prod_univ_succAbove _ h]
  simp only [if_true,Fin.insertNth_apply_same,Fin.succAbove_ne,ite_false,
    Fin.insertNth_apply_succAbove,Complex.ofReal_mul,mul_assoc]
  rfl

theorem full202 (A : Mat) (t : ℝ) (h : Fin (k+1)) (x : X) :
    leg194 (P A t) h (rest202 A t h x)=propagateSlots A t x := by
  funext v
  rw [split202]
  simp only [propMatrix192,ite_self,propagateSlots,tensorEntry]

theorem factor197_202 (A : Mat) (t : ℝ) (b : Bool) (h : Fin (k+1)) (x : X) :
    leg197 A t b h x=leg194 (kernel197 A t b) h (rest202 A t h x) :=
  funext fun v => (split202 A t _ h x v).symm

end
end SlabHeat3D.EulerSum
