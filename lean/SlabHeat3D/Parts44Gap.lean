import SlabHeat3D.Transfer44Position
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

/-- Only the position block survives. Its operator estimate controls
the full bilinear form, without a volume factor or division by ε. -/
theorem delta44_frame : ReturnFrame (delta44 U ν ε) (gapCost44 ν*ε^2) := by
  let D := forceGapCost ν*ε^2*(1+1/ν)^2
  have d : 0≤D := mul_nonneg (mul_nonneg (force_gap_cost_nonneg p) (sq_nonneg _)) (sq_nonneg _)
  let F := fun i j : S => delta44 U ν ε (.inl i) (.inl j)
  have b : ReturnFrame F D := by
    intro z
    have e : ‖energyOp F‖≤D := site_gap_op p a s false false
    simpa only [mul_comm] using (energy_op_action F z).trans
      (mul_le_mul_of_nonneg_right e (coeff_nonneg z))
  intro z
  have w := b (fun i => z (.inl i))
  have u (i j) := (static44_blocks (n:=n) (M:=M) p a s i j).2.1
  have v (i j) := (static44_blocks (n:=n) (M:=M) p a s i j).2.2.1
  have r (i j) := (static44_blocks (n:=n) (M:=M) p a s i j).2.2.2
  have f : cLength (fun i => z (.inl i))≤cLength z := by
    apply Real.sqrt_le_sqrt
    rw [cMass,cMass,Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have t : D≤gapCost44 ν*ε^2 := by
    rw [show gapCost44 ν*ε^2=2*D by unfold D gapCost44; ring]
    linarith
  refine le_trans ?_ (w.trans (mul_le_mul t f (coeff_nonneg _)
    (mul_nonneg (gap_cost44_nonneg p) (sq_nonneg _))))
  apply Real.sqrt_le_sqrt
  simp only [cMass,Fintype.sum_sum_type,u,v,r,mul_zero,sum_const_zero,
    add_zero,norm_zero,zero_pow (by decide : 2≠0),F,le_refl]

theorem inner44_bound {A : Mat} {K t : ℝ} (k : 0≤K) (h : PairBound A K)
    (ht : 0≤t) (y z : Fin 4) (i : S) :
    ‖innerPair44 (delta44 U ν ε) (native44 U A t y) (native44 U A t z) i‖≤
      gapCost44 ν*ε^2*longRows44 ν K*longRows44 ν K := by
  have b := long_rows44_nonneg ν K
  have f (j) := return_frame_column (return_frame_flip b ((long44_rows p a s k h t ht).1 j)) i
  have w := row_frame_pair (delta44_frame (n:=n) (M:=M) p a s)
    (native44 U A t y i) (native44 U A t z i)
  simp only [cPair,mul_comm (native44 U A t y i _) (delta44 U ν ε _ _)] at w
  have d := mul_nonneg (gap_cost44_nonneg p) (sq_nonneg ε)
  exact w.trans (mul_le_mul (mul_le_mul_of_nonneg_left (f y) d)
    (f z) (coeff_nonneg _) (mul_nonneg d b))

end
end SlabHeat3D.EulerSum
