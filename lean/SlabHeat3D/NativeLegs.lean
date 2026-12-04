import SlabHeat3D.PortEnergy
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

def kickVector (v : I → ℝ) : J → ℝ := Sum.elim (fun _ => 0) v

def qpLeg (V : Matrix I I ℝ) (t : ℝ) (j i : I) :=
  (hartreeState V V⁻¹ t (0,Pi.single i 1)).1 j

def ppLeg (V : Matrix I I ℝ) (t : ℝ) (j i : I) :=
  (hartreeState V V⁻¹ t (0,Pi.single i 1)).2 j

def sendTrace (V : Matrix I I ℝ) (t : ℝ) (i : I) (o : BathPort M) :=
  qpLeg V t i (heatSite o)

def receiveTrace (V : Matrix I I ℝ) (t : ℝ) (i : I) (o : BathPort M) :=
  ppLeg V t (heatSite o) i

theorem kick_chart (V : Matrix I I ℝ) (v : I → ℝ) :
    energyChart V (0,v)=kickVector v := by simp [energyChart,kickVector]; rfl

theorem kick_mass (v : I → ℝ) : legMass (kickVector v)=legMass v := by
  simp [legMass,kickVector,Fintype.sum_sum_type]

theorem kick_expand (v : I → ℝ) :
    (∑ i, v i • kickVector (Pi.single i 1))=kickVector v := by
  funext j
  cases j <;> simp [Finset.sum_apply,kickVector,Pi.single_apply]

theorem qp_dual (V : Matrix I I ℝ) (t : ℝ) (j i : I) :
    qpLeg V t j i=oneCoefficientFlow V t (energyPositionRow V⁻¹ j) (.inr i) := by
  have h := coefficient_state_flow_duality V (energyPositionRow V⁻¹ j)
    (kickVector (Pi.single i 1)) t
  unfold qpLeg hartreeState
  rw [kick_chart]
  simpa [dotProduct,energyPositionRow,kickVector,Fintype.sum_sum_type,Pi.single_apply,mulVec] using h.symm

theorem pp_state (V : Matrix I I ℝ) (t : ℝ) (j i : I) :
    ppLeg V t j i=oneStateFlow V t (kickVector (Pi.single i 1)) (.inr j) := by
  unfold ppLeg hartreeState
  rw [kick_chart]

theorem qp_continuous (V : Matrix I I ℝ) (j i : I) : Continuous (fun t => qpLeg V t j i) := by
  simp_rw [qp_dual]
  exact (continuous_apply _).comp (continuous_iff_continuousAt.mpr fun t =>
    (one_coefficient_flow_derivative V _ t).continuousAt)

theorem pp_continuous (V : Matrix I I ℝ) (j i : I) : Continuous (fun t => ppLeg V t j i) := by
  simp_rw [pp_state]
  exact (continuous_apply _).comp (continuous_iff_continuousAt.mpr fun t =>
    (one_state_flow_derivative V _ t).continuousAt)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem qp_row_mass {t : ℝ} (ht : 0≤t) (j : I) : legMass (qpLeg U t j)≤1/ν^2 := by
  apply le_trans _ ((physical_one_coefficient_mass hν hg hε hs _ ht).trans
    (physical_position_length hν hg hε hs j))
  unfold legMass
  rw [Fintype.sum_sum_type]
  simp_rw [qp_dual]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

end
end SlabHeat3D
