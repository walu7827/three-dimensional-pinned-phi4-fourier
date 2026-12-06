import SlabHeat3D.Return44Offsets
import SlabHeat3D.Return44Cut
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
set_option synthInstance.maxSize 8192

open Fin.CommRing
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "SiteRows" => fun n => Iₙ n → Jₙ n → ℂ
local notation "FourRows" => fun n => Fin 4 → SiteRows n
local notation "Family" => Fin 4 → S → J → ℂ
local notation "R₀" => S → J → ℂ
local notation "Tensor" => ComplexSlots J 4

def base44 (R : Family) (Q : R₀) (v : Fin 4) (w : Fin 3) (i : S) (b : Fin 4 → J) :=
  ∑ l,edge44 R Q v w i l*(pos44 l (b 0)*pos44 l (b 1)*
    R (pairedTail v (pairedTail w 0)) i (b 2)*R (pairedTail v (pairedTail w 1)) i (b 3))

theorem term44_cut (R : Family) (Q : R₀) (r : ℕ) (v : Fin 4) (w : Fin 3) (b : Fin 4 → J) :
    term44 (fun j => cut44 r (R j)) Q v w b=
      ∑ i,if interior44 r i then base44 R Q v w i b else 0 := by
  rw [term44,block44_entry]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : interior44 r i <;> simp [base44,edge44,returnMomentum,rowJoin,cut44,a]

theorem base44_expand {R : ∀ n,FourRows n} {Q : ∀ n,SiteRows n}
    (hm : Tendsto m atTop atTop) (h : shifts44 R Q) (v : Fin 4) (w : Fin 3) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Pattern44),∀ n i b,
      base44 (R n) (Q n) v w i b=∑ j,(t j).atBase i b := by
  obtain ⟨α,a,x,p⟩ := edge44_rows hm h v w
  obtain ⟨_,f⟩ := h.1 (pairedTail v (pairedTail w 0))
  obtain ⟨_,g⟩ := h.1 (pairedTail v (pairedTail w 1))
  obtain ⟨β,c,y,u⟩ := open44_rows f
  obtain ⟨γ,e,z,d⟩ := open44_rows g
  letI := a
  letI := c
  letI := e
  refine ⟨α × β × γ,inferInstance,fun j => ⟨x j.1,y j.2.1,z j.2.2⟩,?_⟩
  intro n i b
  simp only [base44,p,u,d,←collapse44]
  rw [sum_comm (s:=univ (α:=α × β × γ))]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_mul]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp only [←mul_sum,←sum_mul]

def Pattern44.kept (d : Pattern44) (r : ℕ) : Tensor :=
  fun b => ∑ i,if interior44 r i then d.atBase i b else 0

/-- All labels are fixed before n. The same radius can subsequently be
used for the entire finite family, including the reflected copy. -/
theorem physical44_expand {R : ∀ n,FourRows n} {Q : ∀ n,SiteRows n}
    (hm : Tendsto m atTop atTop) (h : shifts44 R Q) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Pattern44),∀ r n b,
      physical44 (fun j => cut44 r (R n j)) (Q n) b=3*∑ j,(t j).kept r b := by
  choose κ k t e using fun j : Fin 4 × Fin 3 => base44_expand hm h j.1 j.2
  letI := k
  refine ⟨Sigma κ,inferInstance,fun j => t j.1 j.2,?_⟩
  intro r n b
  simp only [physical44,Pi.smul_apply,smul_eq_mul,sum_apply,Fintype.sum_sigma,
    Fintype.sum_prod_type]
  simp only [term44_cut,Pattern44.kept]
  congr 1
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : interior44 r i
  · simpa only [if_pos a] using e (v,w) n i b
  · simp [a]

end
end SlabHeat3D.EulerSum
