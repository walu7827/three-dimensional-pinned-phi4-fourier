import SlabHeat3D.Inner148Mirror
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
local notation "Four" => Fin 4 → J
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "H" => referenceGibbs U

open Matrix
local notation "Rows" => S → J → ℂ

def physicalRow148 (V : Root) (Y : Rows) : Rows := fun l => Y l ᵥ* complexChart V

def innerGraph148 (Z : Rows) :=
  rowGraph44 (fun j => if j=3 then Z else pos44)

theorem innerGraph148_legs (Z : Rows) :
    WickDiagram.threePositions (k:=1) (innerGraph148 Z) () := by
  refine ⟨⟨rfl,rfl,rfl⟩,fun l => ?_⟩
  have e : pos44 l=(1 : Mat) (.inl l) := by funext b; simp [pos44,Matrix.one_apply]
  exact ⟨e,e,e⟩

theorem innerGraph148_ok (Z : Rows) : (innerGraph148 Z).admissible := by
  constructor
  · rintro t ⟨⟨⟩,h⟩ _ ⟨⟩
    exact h
  · simp [degree,innerGraph148,rowGraph44]
    decide

theorem innerGraph148_tensor (Z : Rows) (x : Four) :
    (innerGraph148 Z).tensor x=∑ l,pos44 l (x 0)*pos44 l (x 1)*pos44 l (x 2)*Z l (x 3) := by
  rw [innerGraph148,row_graph_tensor,Finset.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [rowTensor,Fin.prod_univ_four]
  rfl

/-- The diagram in (121) uses physical position rows. Transform the
fourth row by the same chart, with the Hartree subtraction unchanged. -/
theorem innerGraph148_test (Y : Rows) :
    (innerGraph148 (physicalRow148 U Y)).test U=energyAppellTensor U H (triple148 U Y) := by
  let F : Fin 4 → Rows := fun j => if j=3 then Y else posQuartic148 U
  have e : (rowGraph44 F).tensor=triple148 U Y := by
    funext x
    rw [row_graph_tensor,Finset.sum_apply,triple148]
    refine sum_congr rfl fun l _ => ?_
    rw [rowTensor,Fin.prod_univ_four]
    rfl
  have w : (fun j l => F j l ᵥ* complexChart U)=
      (fun j : Fin 4 => if j=3 then physicalRow148 U Y else pos44) := by
    funext j l
    by_cases h : j=3
    · simp only [F,h,if_true,physicalRow148]
    · simp only [F,if_neg h]
      refine (nativeFour148_position p a s l).trans ?_
      funext b
      simp [pos44,eq_comm]
  rw [←e,diagram_chart p a s]
  change _=(rowGraph44 (fun j l => F j l ᵥ* complexChart U)).test U
  rw [w]
  rfl

theorem innerGraph148_bound {Y : Rows} {K : ℝ} (k : 0≤K) (h : ReturnFrame Y K) :
    (innerGraph148 (physicalRow148 U Y)).Bounded (max 1 (K*forwardCost ν 1)) := by
  have r : 0≤forwardCost ν 1 := zero_le_one.trans (forward_cost_one zero_le_one)
  have f : ReturnFrame (complexChart U) (forwardCost ν 1) := by
    intro z
    simpa only [Matrix.mulVec,dotProduct,mul_comm (z _)] using hartree_chart_action p a s z
  have q : ReturnFrame (physicalRow148 U Y) (K*forwardCost ν 1) :=
    return_frame_join k r h (return_frame_flip r f)
  refine ⟨le_max_left _ _,fun _ _ => ?_,fun e => Empty.elim e,fun c j => ?_⟩
  · simpa only [innerGraph148,rowGraph44,norm_one] using (le_max_left (1:ℝ) (K*forwardCost ν 1))
  · change ‖energyOp (fun l i => (if j=3 then physicalRow148 U Y else pos44) l
        (if c j then .inr i else .inl i))‖≤_
    split
    · exact (frame44_column (mul_nonneg k r) q (Equiv.refl _) (c j)).trans (le_max_right _ _)
    · exact (frame44_column zero_le_one (pos44_frame (n:=n) (M:=M))
        (Equiv.refl _) (c j)).trans (le_max_left _ _)

end
end SlabHeat3D.EulerSum
