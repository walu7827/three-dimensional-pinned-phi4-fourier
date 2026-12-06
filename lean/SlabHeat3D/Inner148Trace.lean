import SlabHeat3D.Inner148Harmonic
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

local notation "Rows" => S → J → ℂ

/-- b retains the two external labels. Its complement reads one Δ. -/
def traceInner148 (D : Mat) (K : ComplexSlots J 4) (b : LegPair 4) : ComplexSlots J 2 :=
  fun y => ∑ z,D (z 0) (z 1)*K (fillLegs b y z)

theorem innerFill148 (b : LegPair 4) (f : Four → ℂ) :
    (∑ u,f u)=∑ y,∑ z,f (fillLegs b y z) := by
  let e := (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin (4-2)) J).symm.trans
    ((pairLayout b).arrowCongr (Equiv.refl J))
  rw [←e.sum_comp,Fintype.sum_prod_type]
  rfl

def tripleRows148 (V : Root) (Y : Rows) (j : Fin 4) := if j=3 then Y else posQuartic148 V

theorem innerFill148_prod (V : Root) (Y : Rows) (b : LegPair 4) (y z : Fin 2 → J) :
    let F := tripleRows148 V Y
    triple148 V Y (fillLegs b y z)=
      ∑ l,(F (readLeg b 0) l (y 0)*F (readLeg b 1) l (y 1))*
        (F (restLegs b 0) l (z 0)*F (restLegs b 1) l (z 1)) := by
  intro F
  refine sum_congr rfl fun l _ => ?_
  have h := (pairLayout b).prod_comp (fun j => F j l (fillLegs b y z j))
  rw [Fintype.prod_sum_type,Fin.prod_univ_four] at h
  change (∏ j,F (readLeg b j) l (fillLegs b y z (readLeg b j)))*
    (∏ j : Fin 2,F (restLegs b j) l (fillLegs b y z (restLegs b j)))=_ at h
  have q (j : Fin 2) : fillLegs b y z (readLeg b j)=y j := fill_chosen b y z j
  have r (j : Fin 2) : fillLegs b y z (restLegs b j)=z j := congrFun (fill_rest b y z) j
  simp only [q,r,Fin.prod_univ_two] at h
  exact h.symm

theorem traceInner148_point (V : Root) (Y : Rows) (D : Mat) (b : LegPair 4) (y : Fin 2 → J) :
    let F := tripleRows148 V Y
    traceInner148 D (triple148 V Y) b y=
      ∑ l,F (readLeg b 0) l (y 0)*F (readLeg b 1) l (y 1)*
        cPair D (F (restLegs b 0) l) (F (restLegs b 1) l) := by
  intro F
  simp only [traceInner148,innerFill148_prod,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_two_coordinates]
  simp only [cPair,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by dsimp; ring

end
end SlabHeat3D.EulerSum
