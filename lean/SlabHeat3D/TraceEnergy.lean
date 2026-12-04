import SlabHeat3D.NativeLegs
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set

def traceSum {ι κ : Type*} [Fintype ι] (F : ℝ → ι → κ → ℝ) (v : ι → ℝ) (t : ℝ) (o : κ) :=
  ∑ i, v i*F t i o

structure TraceBound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : ℝ → ι → κ → ℝ) (C : ℝ) : Prop where
  nonneg : 0≤C
  cont : ∀ i o, Continuous (fun t => F t i o)
  energy : ∀ (v : ι → ℝ) (r : ℝ), 0≤r →
    let f := fun t => legMass (traceSum F v (t+r))
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), f t)≤C*legMass v

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem send_sum (V : Matrix I I ℝ) (v : I → ℝ) (t : ℝ) :
    traceSum (sendTrace V) v t=
      readPorts (oneCoefficientFlow V t (∑ i,v i • energyPositionRow V⁻¹ i)) := by
  funext o
  simp only [traceSum,sendTrace,qp_dual,readPorts,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]

theorem receive_sum (V : Matrix I I ℝ) (v : I → ℝ) (t : ℝ) :
    traceSum (receiveTrace V) v t=readPorts (oneStateFlow V t (kickVector v)) := by
  funext o
  rw [←kick_expand v]
  simp only [traceSum,receiveTrace,pp_state,readPorts,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem send_energy : TraceBound (sendTrace U) (1/(2*ν^2)) := by
  refine ⟨by positivity,fun i o => qp_continuous U _ _,?_⟩
  intro v r hr f
  have h := dual_port_energy hν hg hε hs (∑ i,v i • energyPositionRow U⁻¹ i) hr
  unfold f
  simp_rw [send_sum]
  refine ⟨h.1,h.2.trans ?_⟩
  exact (div_le_div_of_nonneg_right (physical_position_synthesis hν hg hε hs v)
    (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

theorem receive_energy : TraceBound (receiveTrace U) (1/2) := by
  refine ⟨by norm_num,fun i o => pp_continuous U _ _,?_⟩
  intro v r hr f
  have h := state_port_energy hν hg hε hs (kickVector v) hr
  unfold f
  simp_rw [receive_sum]
  exact ⟨h.1,h.2.trans_eq (by rw [kick_mass]; ring)⟩

end
end SlabHeat3D
