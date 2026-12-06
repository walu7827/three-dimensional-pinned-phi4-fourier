import SlabHeat3D.Double148Gap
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
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "R" => fourLabelRows U

def place148 : Side148 := ![true,true,true,false,false,false]

theorem place148_count (σ : Equiv.Perm (Fin 6)) (c : Bool) :
    (∑ i,if (place148 ∘ σ) i=c then 1 else 0 : ℕ)=3 := by
  have e := Equiv.sum_comp σ (fun j => (if place148 j=c then 1 else 0 : ℕ))
  exact e.trans (by cases c <;> decide)

def legs148 (V : Root) (A : Mat) (t : ℝ) (v : Fin 4) : Fin 6 → Rows :=
  let q := fun l b => (energyPositionRow V⁻¹ l b:ℂ)
  let f := fun j i => fourLabelRows V A t i (pairedTail v j)
  ![q,q,q,f 0,f 1,f 2]

def link148 (V : Root) (A : Mat) (t : ℝ) (v : Fin 4) : Edge :=
  fun i l => fourLabelRows V A t i v (.inr l)

def rowCost148 (ν d : ℝ) := 1/ν+d

theorem labelFrame148 {A : Mat} {d t : ℝ} (k : 0≤d) (h : PairBound A d) (ht : 0≤t)
    (v : Fin 4) : ReturnFrame (fun i => R A t i v) (rowCost148 ν d) := by
  have f := return_propagated_frame (n:=n) (M:=M) p a s ht
  simp only [return_site_row] at f
  have u := frameRaise148 f (le_add_of_nonneg_right k)
  have w := frameRaise148 (return_flowed_frame p a s k h ht)
    (le_add_of_nonneg_left (show 0≤1/ν by positivity))
  fin_cases v
  · exact u
  · exact u
  · exact u
  · exact w

theorem legsFrame148 {A : Mat} {d t : ℝ} (k : 0≤d) (h : PairBound A d) (ht : 0≤t)
    (v : Fin 4) (j : Fin 6) : ReturnFrame (legs148 U A t v j) (rowCost148 ν d) := by
  have f := return_position_frame (n:=n) (M:=M) p a s
  simp only [return_site_row] at f
  have u := frameRaise148 f (le_add_of_nonneg_right k)
  fin_cases j
  · exact u
  · exact u
  · exact u
  · exact labelFrame148 p a s k h ht (pairedTail v 0)
  · exact labelFrame148 p a s k h ht (pairedTail v 1)
  · exact labelFrame148 p a s k h ht (pairedTail v 2)

theorem linkFrame148 {A : Mat} {d t : ℝ} (k : 0≤d) (h : PairBound A d) (ht : 0≤t)
    (v : Fin 4) : ReturnFrame (link148 U A t v) (rowCost148 ν d) := by
  intro z
  have e := labelFrame148 p a s k h ht v (Sum.elim (fun _ => 0) z)
  simpa [link148,Fintype.sum_sum_type,cLength,cMass] using e

end
end SlabHeat3D.EulerSum
