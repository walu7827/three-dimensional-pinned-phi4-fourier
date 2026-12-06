import SlabHeat3D.Return44EdgeDecay
import SlabHeat3D.Return44CrossTrace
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
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "Vol" => slabVolume n M

local notation "Rows" => S → J → ℂ
local notation "Family" => Fin 4 → S → J → ℂ
local notation "Quad" => J → J → ℂ

theorem labels44_length {X : Type*} [Fintype X] (F : Fin 4 → Fin 3 → X → ℂ)
    {b : ℝ} (h : ∀ i j,cLength (F i j)≤b) :
    cLength ((3:ℂ) • ∑ i,∑ j,F i j)≤36*b := by
  have d := coeff_sum univ (fun i x => ∑ j,F i j x) _
    (fun i _ => coeff_sum univ (F i) b (fun j _ => h i j))
  rw [coeff_smul,show (∑ i,∑ j,F i j)=(fun x => ∑ i,∑ j,F i j x) by
    funext x; simp only [sum_apply] ]
  refine (mul_le_mul_of_nonneg_left d (norm_nonneg (3:ℂ))).trans_eq ?_
  norm_num
  ring

theorem cross44_labels (D : Quad) (u v : Bool) (R : Family) (Q : Rows) :
    crossTrace44 D u v (physical44 R Q)=
      (3:ℂ) • ∑ i,∑ j,crossTrace44 D u v (term44 R Q i j) := by
  funext p
  simp only [crossTrace44,physical44,Pi.smul_apply,smul_eq_mul,sum_apply]
  let f := fun a b i j => D a b*term44 R Q i j (crossSlots44 u v a b p.1 p.2)
  simp_rw [mul_left_comm (D _ _) (3:ℂ),←mul_sum]
  congr 1
  simp only [mul_sum]
  exact swap44_sums f

theorem block44_hs (C : S → S → ℂ) {Y Z : Rows} {K : ℝ}
    (k : 0≤K) (y : ReturnFrame Y K) (z : ReturnFrame Z K) :
    cLength (fun b : Fin 4 → J => block44 C Y Z (b 0,b 1) (b 2,b 3))≤K*K*rowHS C := by
  have e := stack44_frame zero_le_one zero_le_one (pos44_frame (n:=n) (M:=M)) pos44_frame
  rw [one_mul] at e
  have a := row_join_hs C zero_le_one (return_frame_flip zero_le_one e)
  rw [one_mul] at a
  have d : rowHS (block44 C Y Z)≤K*K*rowHS C := by
    apply (row_join_hs _ (mul_nonneg k k)
      (return_frame_flip (mul_nonneg k k) (stack44_frame k k y z))).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg k k)
    rw [row_hs_flip]
    exact a
  rw [rowHS,cLength,cMass,←Equiv.sum_comp (split44 J)] at d
  exact d

def longCost44 (ν C K : ℝ) := 36*(K*K*edgeCost44 ν C K)

theorem long_cost44_nonneg {C K : ℝ} (c : 0<C) (k : 0≤K) : 0≤longCost44 ν C K :=
  mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg k k) (edge_cost44_nonneg c k))

/-- R14 §4, before integrating. The full ordered coefficient has an
integrable majorant. Each cross pair gains the actual ε² difference. -/
theorem long44_point (A : Quad) {C K t : ℝ} (c : 0<C) (k : 0≤K) (ht : 0≤t)
    (decay : ∀ r ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (rows : ∀ j,ReturnFrame (native44 U A t j) K) (q : ReturnFrame (cov44 U) K) :
    cLength (slots44 U A t 1)≤Real.sqrt Vol*longCost44 ν C K*markDecay t ∧
    ∀ u v,cLength (crossTrace44 (delta44 U ν ε) u v (slots44 U A t 1))≤
      Real.sqrt Vol*(longCost44 ν C K*gapCost44 ν*ε^2)*markDecay t := by
  have edge := edge44_decay hν he hs A c k ht decay rows q
  let R := native44 U A t
  let D := delta44 U ν ε
  let B := Real.sqrt Vol*(edgeCost44 ν C K*markDecay t)
  let L := gapCost44 ν*ε^2*K
  have l : 0≤L := mul_nonneg (mul_nonneg (gap_cost44_nonneg hν) (sq_nonneg _)) k
  rw [physical44_exact hν he hs]
  constructor
  · have d (i j) : cLength (term44 R (cov44 U) i j)≤K*K*B :=
      (block44_hs _ k (rows _) (rows _)).trans
        (mul_le_mul_of_nonneg_left (edge i j) (mul_nonneg k k))
    exact (labels44_length _ d).trans_eq (by unfold B longCost44; ring)
  intro u v
  rw [cross44_labels]
  have d (i j) : cLength (crossTrace44 D u v (term44 R (cov44 U) i j))≤K*(L*B) := by
    let Y := R (pairedTail i (pairedTail j 0))
    let Z := R (pairedTail i (pairedTail j 1))
    let E := edge44 R (cov44 U) i j
    have y : ReturnFrame (if v then Z else Y) K := by split <;> exact rows _
    have z : ReturnFrame (if v then Y else Z) K := by split <;> exact rows _
    rw [show crossTrace44 D u v (term44 R (cov44 U) i j)=
      (fun p => crossBlock44 D E (if v then Z else Y) (if v then Y else Z) p.1 p.2) from
        funext (cross_block44_eq D E Y Z u v)]
    exact (cross_block44_hs D E k l z (cross44_entry hν he hs _ k y)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (edge i j) l) k)
  exact (labels44_length _ d).trans_eq (by unfold B L longCost44; ring)

end
end SlabHeat3D.EulerSum
