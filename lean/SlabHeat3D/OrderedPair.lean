import SlabHeat3D.OrderedClock
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ

abbrev PairIndex (n M : ℕ) := Site n M × Site n M × Site n M × Site n M × BathPort M × BathPort M

def bathParity (o : BathPort M) : ℝ := if o.1 then -1 else 1

/-- Round 1 (6), with receiver o and sender p. -/
def orderedChain (V : VType) (u r t : ℝ) (i j : I) (p o : BathPort M) :=
  ppLeg V (u-t) (heatSite o) j * qpLeg V (t-r) j i * qpLeg V r i (heatSite p)

/-- One summand in (7). The two tracks use the same port pair. -/
def orderedTerm (V : VType) (w : PairIndex n M) (u r t s v : ℝ) : ℝ :=
  let (i,k,j,l,p,o) := w
  bathParity p*bathParity o*orderedChain V u r t i j p o*orderedChain V u s v k l p o*
    lagCov V (r-v) i l ^ 2 * lagCov V (t-s) j k ^ 2

def orderedSum (V : VType) (z : FiveTimes) : ℂ :=
  ∑ w, (orderedTerm V w z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 : ℂ)

theorem port_at_zero (F : ℝ → I → BathPort M → ℝ) (r s t : ℝ) (i k : I) :
    portEntry F signedPorts r s 0 i k t =
      ∑ o, ((F (t+r) i o*bathParity o*F (t+s) k o : ℝ):ℂ) := by
  rw [portEntry,signed_ports_pair]
  simp [portPhase,bathParity,apply_ite]

theorem pair_distribute {α : Type} [Fintype α] (f g : α → ℂ) (a b c d : ℂ) :
    (∑ i, f i)*(∑ j, g j)*a*b*c*d = ∑ i, ∑ j, f i*g j*a*b*c*d := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  exact sum_comm

theorem pair_at_times (V : VType) (u r t s v e h R S L K : ℝ)
    (hr : e+R=r) (hs : e+S=s) (hl : h+L=u-t) (hk : h+K=u-v) :
    orderedSum V (u,r,t,s,v)=
      crossDensity V signedPorts (t-r) (v-s) (r-v) (t-s) R S L K 0 (e,h) := by
  simp only [orderedSum,PairIndex,crossDensity,timeCross,siteCross,port_at_zero,hr,hs,hl,hk,
    sendTrace,receiveTrace,bubbleGrid,pair_distribute]
  iterate 5
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  simp only [orderedTerm,orderedChain]
  push_cast
  ring


end
end SlabHeat3D
