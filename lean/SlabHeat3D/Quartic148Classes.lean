import SlabHeat3D.Quartic148Labels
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
local notation "Ph" => Phase n M
local notation "Four" => Fin 4 → J
local notation "Six" => Fin 6 → J

def singlePair148 (D : Mat) (X : ComplexSlots J 6) (b : Kept148) : ComplexSlots J 4 :=
  fun y => ∑ u : Six,if u ∘ takeFour148 b=y then
    D (u (retain148 b 0)) (u (retain148 b 1))*X u else 0

/-- The index counts the i legs of the internal pair, in the
unsymmetrized order of (130). -/
def quarticClass148 (D : Mat) (X : ComplexSlots J 6) (r : ℕ) :=
  ∑ b ∈ pairsQuartic148 r,singlePair148 D X b

theorem quartic148_classes (V : Root) (μ ρ : Measure Ph) (X : ComplexSlots J 6) :
    collect148 X (inside148 V μ ρ) 4=
      quarticClass148 (diff148 V μ ρ) X 0+quarticClass148 (diff148 V μ ρ) X 1+
      quarticClass148 (diff148 V μ ρ) X 2 := by
  let F := singlePair148 (diff148 V μ ρ) X
  have e : collect148 X (inside148 V μ ρ) 4=∑ b,F b := by
    funext y
    rw [collect148,←complement148.sum_comp,Finset.sum_apply]
    refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => ?_
    have m : Finset.univ \ (complement148 b).val=b.val := by
      change Finset.univ \ (Finset.univ \ b.val)=_
      simp
    have t : retain148 (complement148 b)=takeFour148 b := rfl
    simp only [m,t,inside148,(mem_powersetCard.mp b.property).2,if_true,pairSet148]
  have h := sum_fiberwise_of_maps_to (s:=univ) (t:=range 3) (g:=fun b : Kept148 => count148 b.val)
    (fun b _ => mem_range.mpr (Nat.lt_succ_of_le (pairCount148 b).1)) F
  rw [e,←h,sum_range_succ,sum_range_succ,sum_range_one]
  rfl

local notation "Board" => Bool → S
local notation "Rows" => Fin 6 → S → J → ℂ

def atPair148 (D : Mat) (F : Rows) (f : Board) (b : Kept148) :=
  cPair D (F (retain148 b 0) (f (place148 (retain148 b 0))))
    (F (retain148 b 1) (f (place148 (retain148 b 1))))

theorem singlePair148_free (D : Mat) (P : S → S → ℂ) (F : Rows)
    (f : Board) (b : Kept148) (y : Four) :
    singlePair148 D (free148 P F f) b y=
      P (f false) (f true)*atPair148 D F f b*rowTensor (contracted148 F f b) y := by
  let g := fun w : (Fin 2 → J) × Four => if w.2=y then
    D (w.1 0) (w.1 1)*(P (f false) (f true)*
      (outside148 F f b w.1*rowTensor (contracted148 F f b) w.2)) else 0
  unfold singlePair148
  refine Eq.trans (Fintype.sum_equiv (splitFour148 J b) _ g ?_) ?_
  · intro u
    rw [free148,splitFour148_prod b]
    rfl
  · rw [Fintype.sum_prod_type,←(finTwoArrowEquiv J).symm.sum_comp,Fintype.sum_prod_type]
    simp only [g,sum_ite_eq',Finset.mem_univ,if_true,outside148,Fin.prod_univ_two,
      atPair148,cPair,mul_sum,sum_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    dsimp [finTwoArrowEquiv]
    ring

theorem singlePair148_point (D : Mat) (V : Root) (A : Mat) (t : ℝ) (b : Kept148) (y : Four) :
    singlePair148 D (labelledSixth V A t) b y=
      ∑ v,∑ f : Board,link148 V A t v (f false) (f true)*
        atPair148 D (legs148 V A t v) f b*rowTensor (contracted148 (legs148 V A t v) f b) y := by
  rw [free148_labels]
  simp_rw [←singlePair148_free]
  have w (q : Prop) [Decidable q] {I : Type} [Fintype I] (g : I → ℂ) :
      (if q then ∑ j,g j else 0)=∑ j,if q then g j else 0 := by by_cases c : q <;> simp [c]
  simp only [singlePair148,Finset.sum_apply,mul_sum,w]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem singlePair148_cut (D : Mat) (V : Root) (A : Mat) (L T ξ : ℝ) (b : Kept148) (y : Four) :
    singlePair148 D (raw148 V A L T ξ) b y=
      ∫ t in Icc L T,portPhase ξ t*singlePair148 D (labelledSixth V A t) b y := by
  let g := fun u : Six => if u ∘ takeFour148 b=y then
    D (u (retain148 b 0)) (u (retain148 b 1)) else 0
  simpa only [g,singlePair148,ite_mul,zero_mul] using test148_raw V A L T ξ g

end
end SlabHeat3D.EulerSum
