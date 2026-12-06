import SlabHeat3D.Parts152Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

/-- In the unsymmetrized (130), slots 0,1,2 are the three copies
of the position at l. The last three slots retain their labels. -/
def last148 (j : Fin 3) : Fin 6 := j.succ.succ.succ

def kept148 (j : Fin 3) : Fin 2 ↪ Fin 6 :=
  ⟨fun t => last148 (pairedTail j t),by
    have h : ∀ j : Fin 3,∀ x y : Fin 2,last148 (pairedTail j x)=last148 (pairedTail j y) → x=y := by decide
    exact fun x y => h j x y⟩

def block148 (j : Fin 3) : Fin 4 ↪ Fin 6 :=
  ⟨![last148 j,0,1,2],by
    have h : ∀ j : Fin 3,∀ x y : Fin 4,
        ![last148 j,0,1,2] x= ![last148 j,0,1,2] y → x=y := by decide
    exact fun x y => h j x y⟩

def count148 (b : Finset (Fin 6)) := (b ∩ {3,4,5}).card

theorem kept148_complement (j : Fin 3) :
    Finset.univ \ (univ.map (kept148 j))=univ.map (block148 j) := by
  fin_cases j <;> decide

theorem count148_range (b : Finset (Fin 6)) (h : b ∈ powersetCard 2 univ) :
    count148 (Finset.univ \ b)=1 ∨ count148 (Finset.univ \ b)=2 ∨ count148 (Finset.univ \ b)=3 := by
  have e : ∀ b ∈ powersetCard 2 (Finset.univ : Finset (Fin 6)),
      count148 (Finset.univ \ b)=1 ∨ count148 (Finset.univ \ b)=2 ∨ count148 (Finset.univ \ b)=3 := by
    decide
  exact e b h

theorem kept148_sum {X : Type*} [AddCommMonoid X] (f : Finset (Fin 6) → X) :
    (∑ b ∈ (powersetCard 2 univ).filter (fun b => count148 (Finset.univ \ b)=1),f b)=
      ∑ j,f (univ.map (kept148 j)) := by
  symm
  apply sum_bij (fun j _ => univ.map (kept148 j))
  · decide
  · decide
  · decide
  · intros; rfl

/-- Separate the three position indices, the fourth cumulant index,
and the two external indices without assuming distinct values. -/
def layout148 (X : Type*) (j : Fin 3) :
    ((Fin 3 → X) × X × X × X) ≃ (Fin 6 → X) where
  toFun r :=
    let f := ![r.2.1,r.2.2.1,r.2.2.2] ∘ Equiv.swap 0 j
    ![r.1 0,r.1 1,r.1 2,f 0,f 1,f 2]
  invFun u := (![u 0,u 1,u 2],u (last148 j),u (kept148 j 0),u (kept148 j 1))
  left_inv := by
    rintro ⟨z,b,x,y⟩
    have e : ![z 0,z 1,z 2]=z := by funext i; fin_cases i <;> rfl
    fin_cases j <;> exact Prod.ext e rfl
  right_inv := by
    intro u
    funext i
    fin_cases j <;> fin_cases i <;> rfl

end
end SlabHeat3D.EulerSum
