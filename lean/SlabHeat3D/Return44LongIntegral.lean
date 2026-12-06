import SlabHeat3D.Return44LongEstimate
import SlabHeat3D.ReturnTailIntegral
import SlabHeat3D.LengthIntegral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "Vol" => slabVolume n M

local notation "Quad" => J → J → ℂ
local notation "Tensor" => ComplexSlots J 4

/-- The physical coefficient in (125), including its oscillating phase.
The interval is empty when T ≤ L. -/
def long44 (W : Root) (A : Quad) (L T ξ : ℝ) : Tensor :=
  fun b => ∫ t in Ioc L T,portPhase ξ t*slots44 W A t 1 b

theorem cross44_integral (A D : Quad) (L T ξ : ℝ) (u v : Bool) :
    crossTrace44 D u v (long44 U A L T ξ)=
      fun p => ∫ t in Ioc L T,portPhase ξ t*crossTrace44 D u v (slots44 U A t 1) p := by
  funext p
  let f := fun a b t => D a b*(portPhase ξ t*slots44 U A t 1 (crossSlots44 u v a b p.1 p.2))
  have i (a b) : IntegrableOn (f a b) (Ioc L T) :=
    (continuous_const.mul ((phase_cont ξ).mul (slots44_cont hν he hs A 1 _))).integrableOn_Ioc
  simp only [crossTrace44,long44,←integral_const_mul,mul_sum,mul_left_comm (portPhase ξ _) (D _ _)]
  exact ((integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => i a b))).trans
    (sum_congr rfl fun a _ => integral_finset_sum _ (fun b _ => i a b))).symm

theorem long44_integrate {X : Type*} [Fintype X] {L T K : ℝ} (l : 0≤L) (k : 0≤K)
    (F : ℝ → X → ℂ) (c : ∀ x,Continuous (fun t => F t x))
    (b : ∀ t ∈ Ioc L T,cLength (F t)≤Real.sqrt Vol*K*markDecay t) (ξ : ℝ) :
    (Real.sqrt Vol)⁻¹*cLength (fun x => ∫ t in Ioc L T,portPhase ξ t*F t x)≤
      K*(13*(1+L)^(-((1:ℝ)/13))) := by
  have j : IntegrableOn markDecay (Ioc L T) :=
    ((mark_decay_cont T).integrableOn_compact isCompact_Icc).mono_set
      (fun _ ht => ⟨l.trans ht.1.le,ht.2⟩)
  have vp := Real.sqrt_pos.mpr (slab_volume_pos (n:=n) (M:=M))
  rw [inv_mul_le_iff₀ vp,←mul_assoc]
  refine (length_integral_le (f:=fun t x => portPhase ξ t*F t x)
    (fun x => ((phase_cont ξ).mul (c x)).integrableOn_Ioc) (j.const_mul (Real.sqrt Vol*K)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [length_mul,port_phase_unit,one_mul]
    exact b t ht
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (return_mark_tail l) (mul_nonneg vp.le k)

theorem long44_bounds (A : Quad) {C K L T : ℝ} (c : 0<C) (k : 0≤K) (l : 0≤L)
    (decay : ∀ r ∈ Icc (0:ℝ) T,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (rows : ∀ t,0≤t → (∀ j,ReturnFrame (native44 U A t j) K) ∧ ReturnFrame (cov44 U) K)
    (ξ : ℝ) :
    (Real.sqrt Vol)⁻¹*cLength (long44 U A L T ξ)≤
      longCost44 ν C K*(13*(1+L)^(-((1:ℝ)/13))) ∧
    ∀ u v,(Real.sqrt Vol)⁻¹*cLength (crossTrace44 (delta44 U ν ε) u v (long44 U A L T ξ))≤
      longCost44 ν C K*gapCost44 ν*ε^2*(13*(1+L)^(-((1:ℝ)/13))) := by
  have h (t) (ht : t ∈ Ioc L T) :=
    let p := l.trans ht.1.le
    long44_point hν he hs A c k p (fun r hr => decay r ⟨hr.1,hr.2.trans ht.2⟩)
      (rows t p).1 (rows t p).2
  have d := long_cost44_nonneg (ν:=ν) c k
  refine ⟨long44_integrate l d (fun t => slots44 U A t 1) (slots44_cont hν he hs A 1)
    (fun t ht => (h t ht).1) ξ,fun u v => ?_⟩
  rw [cross44_integral hν he hs]
  refine long44_integrate l (mul_nonneg (mul_nonneg d (gap_cost44_nonneg hν)) (sq_nonneg ε))
    (fun t => crossTrace44 (delta44 U ν ε) u v (slots44 U A t 1)) ?_
    (fun t ht => (h t ht).2 u v) ξ
  intro p
  exact continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
    continuous_const.mul (slots44_cont hν he hs A 1 _)

end
end SlabHeat3D.EulerSum
