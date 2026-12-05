import SlabHeat3D.FlightEquation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

def flightTrain (P : FlightData n) (J l : ℕ) (t r : ℝ) :=
  ∑ j ∈ Finset.range (J+1),flightPacket P j l t r

/-- The first packet behind and the last packet ahead can contribute
at the same wall. Keep both terms, also when J is zero. -/
def unpairedGhost (P : FlightData n) (J : ℕ) (t : ℝ) (v : Bool) :=
  (if v=(!P.wall) then ghostError n v (flightPacket P 0 0 t) (flightPacket P 0 1 t) else 0)+
  (if v=imageWall P.wall J then ghostError n v (flightPacket P J 0 t) (flightPacket P J 1 t) else 0)

variable {P : FlightData n} (hd : 0<P.d)
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 P.g) u))
include hd hg

theorem flight_train_deriv (J l : ℕ) (t r : ℝ) :
    HasDerivAt (fun a => flightTrain P J l a r) (flightTrain P J (l+1) t r) t :=
  HasDerivAt.fun_sum fun j _ => flight_packet_deriv hd hg j l t r

theorem flight_train_stencil (J : ℕ) (t r : ℝ) :
    flightTrain P J 2 t r+((P.d:ℂ)+2)*flightTrain P J 0 t r=
      flightTrain P J 0 t (r-1)+flightTrain P J 0 t (r+1) := by
  simp only [flightTrain,Finset.mul_sum,←Finset.sum_add_distrib,flight_packet_stencil hd hg]

theorem flight_train_ghost (J : ℕ) (t : ℝ) (v : Bool) :
    ghostError n v (flightTrain P J 0 t) (flightTrain P J 1 t)=unpairedGhost P J t v := by
  induction J with
  | zero => cases v <;> cases h : P.wall <;> simp [ghostError,flightTrain,unpairedGhost,imageWall,h]
  | succ J ih =>
    have e : ghostError n v (flightTrain P (J+1) 0 t) (flightTrain P (J+1) 1 t)=
        ghostError n v (flightTrain P J 0 t) (flightTrain P J 1 t)+
        ghostError n v (flightPacket P (J+1) 0 t) (flightPacket P (J+1) 1 t) := by
      unfold ghostError flightTrain
      simp only [Finset.sum_range_succ _ (J+1)]
      ring
    rw [e,ih,unpairedGhost,unpairedGhost,imageWall,add_assoc]
    by_cases a : v=imageWall P.wall J
    · subst v
      simp [flight_packet_pair hd hg]
    · have b : v=(!imageWall P.wall J) := by
        revert a
        cases v <;> cases imageWall P.wall J <;> simp
      rw [if_neg a,if_pos b,zero_add]

end
end SlabHeat3D
