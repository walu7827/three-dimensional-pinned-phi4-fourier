import SlabHeat3D.EulerVolume
import SlabHeat3D.StaticRankBounds
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M

/-- Signed normal offsets are indexed by 0,...,2n with origin n.
The transverse coordinates keep their actual periods. -/
abbrev Offset (n M : ℕ) := Fin (2*n+1) × ZMod M × ZMod M

local notation "O" => Offset n M

def offset (p q : S) : O :=
  (⟨n+q.1.val-p.1.val,by omega⟩,q.2.1-p.2.1,q.2.2-p.2.2)

omit [NeZero M] in
theorem offset_right (p : S) : Function.Injective (offset p) := by
  rintro ⟨i,u,v⟩ ⟨j,r,s⟩ h
  simp only [offset,Prod.mk.injEq,Fin.mk.injEq,sub_left_inj] at h
  exact Prod.ext (Fin.ext (by simp only; omega)) (Prod.ext h.2.1 h.2.2)

omit [NeZero M] in
theorem offset_left (q : S) : Function.Injective (fun p => offset p q) := by
  rintro ⟨i,u,v⟩ ⟨j,r,s⟩ h
  simp only [offset,Prod.mk.injEq,Fin.mk.injEq,sub_right_inj] at h
  exact Prod.ext (Fin.ext (by simp only; omega)) (Prod.ext h.2.1 h.2.2)

def offsetTail (ν g : ℝ) (r : ℕ) (d : O) :=
  Real.exp (-rankRate ν g r*((((d.1.val:ℤ)-n).natAbs:ℝ)+
    d.2.1.valMinAbs.natAbs+d.2.2.valMinAbs.natAbs))

omit [NeZero M] in
theorem offset_tail_eq (ν g : ℝ) (r : ℕ) (p q : S) :
    offsetTail ν g r (offset p q)=siteTail ν g r p q := by
  have e : ((n+q.1.val-p.1.val:ℕ):ℤ)-n=(q.1.val:ℤ)-p.1.val := by omega
  simp [offsetTail,offset,e,siteTail,slabDistance,slabSteps]

theorem offset_tail_sum {ν g : ℝ} (p : 0<ν) (hg : 0≤g) {r : ℕ} (hr : 0<r) :
    (∑ d : O,offsetTail ν g r d)≤tailCost ν g r := by
  have t := rank_rate_pos p hg hr
  let x := fun i : Fin (2*n+1) => (i.val:ℤ)-n
  have a := displacement_sum x (fun i j h => Fin.ext (by unfold x at h; omega)) t
  have b := displacement_sum (fun j : ZMod M => j.valMinAbs) ZMod.injective_valMinAbs t
  let f := fun i : ℤ => Real.exp (-rankRate ν g r*i.natAbs)
  have e : (∑ d : O,offsetTail ν g r d)=
      (∑ i,f (x i))*(∑ j : ZMod M,f j.valMinAbs)*(∑ j : ZMod M,f j.valMinAbs) := by
    simp only [Fintype.sum_prod_type,offsetTail,mul_add,Real.exp_add,x,f]
    simp only [←mul_sum,←sum_mul]
  rw [e,tailCost,pow_succ,sq]
  exact mul_le_mul (mul_le_mul a b (by positivity) (by positivity)) b
    (by positivity) (by positivity)

/-- There is at most one contributing label. An empty fiber implements
zero extension across the open faces. -/
theorem fiber_norm {X Y : Type*} [Fintype X] [DecidableEq Y] (d : X → Y)
    (h : Function.Injective d) (u : Y) (f : X → ℂ) :
    ‖∑ i,if d i=u then f i else 0‖^2 =
      ∑ i,if d i=u then ‖f i‖^2 else 0 := by
  classical
  by_cases e : ∃ i,d i=u
  · obtain ⟨i,rfl⟩ := e
    simp [h.eq_iff]
  · push Not at e
    simp [e]

end
end EulerSum
end SlabHeat3D
