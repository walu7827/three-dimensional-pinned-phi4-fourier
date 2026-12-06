import SlabHeat3D.Invar201Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "X" => ComplexSlots J (k+1)
local notation "G" => Matrix J J ℝ

theorem leg_size202 (D : G) (h : Fin (k+1)) (x : X) :
    layerSize (leg194 D h x)≤‖D‖*layerSize x := by
  unfold layerSize
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (coeff_of_square (norm_nonneg D)
    (leg_mass194 D h x)) (Real.sqrt_nonneg _)

theorem leg_contract202 {D : G} (hd : ‖D‖≤1) (h : Fin (k+1)) (x : X) :
    cMass (leg194 D h x)≤cMass x := by
  have q : 0≤cMass x := by rw [←c_length_sq]; positivity
  exact (leg_mass194 D h x).trans
    (mul_le_of_le_one_left q (pow_le_one₀ (norm_nonneg _) hd))

theorem adjoint202 (D : G) (h : Fin (k+1)) (x y : X) :
    (∑ v,x v * conj (leg194 Dᵀ h y v))=∑ v,leg194 D h x v * conj (y v) := by
  rw [←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => J) h),
    ←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => J) h)
      (fun v => leg194 D h x v * conj (y v)),Fintype.sum_prod_type,Fintype.sum_prod_type,
    sum_comm,sum_comm (f:=fun i w => leg194 D h x
      ((Fin.insertNthEquiv (fun _ => J) h) (i,w))*conj (y ((Fin.insertNthEquiv (fun _ => J) h) (i,w))))]
  apply sum_congr rfl; intro w _
  change (∑ i,x (h.insertNth i w)*conj (leg194 Dᵀ h y (h.insertNth i w)))=
    ∑ i,leg194 D h x (h.insertNth i w)*conj (y (h.insertNth i w))
  simp only [leg194,Fin.insertNth_apply_same,Fin.update_insertNth,Matrix.transpose_apply,
    map_sum,map_mul,Complex.conj_ofReal,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Quadratic form of the positive contraction I-D*D at a single slot.
Expanding the square uses only the contraction of its adjoint. -/
theorem defect202 {D : G} (hd : ‖D‖≤1) (h : Fin (k+1)) (x : X) :
    cMass (x-leg194 Dᵀ h (leg194 D h x))≤cMass x-cMass (leg194 D h x) := by
  let y := leg194 D h x
  let z := leg194 Dᵀ h y
  have e : (∑ v,(x v*conj (z v)).re)=cMass y := by
    have q := congrArg Complex.re (adjoint202 D h x y)
    change (∑ v,x v*conj (z v)).re=(∑ v,y v*conj (y v)).re at q
    simpa only [Complex.re_sum,Complex.mul_conj,Complex.ofReal_re,cMass,Complex.sq_norm] using q
  have q : cMass (x-z)=cMass x+cMass z-2*cMass y := by
    rw [←e]
    simp only [cMass,Pi.sub_apply,Complex.sq_norm,Complex.normSq_sub,sum_sub_distrib,
      sum_add_distrib,mul_sum]
  have b : cMass z≤cMass y := leg_contract202 ((transpose_norm192 D).le.trans hd) h y
  change cMass (x-z)≤cMass x-cMass y
  linarith

end
end SlabHeat3D.EulerSum
