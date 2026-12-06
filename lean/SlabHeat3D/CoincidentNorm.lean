import SlabHeat3D.CoincidentWard
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
open Matrix
local notation "Δ" => gap149 U ν ε
local notation "D" => diagonal (diag Δ)
local notation "B" => sym149 K Δ ε
local notation "R" => rem149 Δ

local notation "op" => (fun T : Root => ‖energyOp (fun i j => (T i j:ℂ))‖)

private theorem scale149 {X : Root} {d : ℝ} (h : op X≤d) (c : ℝ) :
    op (c • X)≤|c| * d := by
  apply energy_op_bound _ (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans h))
  intro v
  have e := (energy_op_action (fun i j => (X i j:ℂ)) v).trans
    (mul_le_mul_of_nonneg_right h (coeff_nonneg _))
  have q := mul_le_mul_of_nonneg_left e (norm_nonneg (c:ℂ))
  rw [←coeff_smul,Complex.norm_real,Real.norm_eq_abs,←mul_assoc] at q
  simpa only [smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,mul_sum,
    Pi.smul_def,Pi.smul_apply] using q

private theorem product149 {X Y : Root} {d e : ℝ} (x : op X≤d) (y : op Y≤e) :
    op (X*Y)≤d*e := by
  simpa only [Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul] using op_product x y

private theorem schur149 (X : Root) {d : ℝ} (hd : 0≤d) (sym : Xᵀ=X)
    (h : ∀ i,(∑ j,|X i j|)≤d) : op X≤d := by
  have col (j) : (∑ i,|X i j|)≤d := by
    have e (i) : X i j=X j i := congrArg (fun Y : Root => Y j i) sym
    simp_rw [e]
    exact h j
  exact energy_op_bound _ hd fun z =>
    coeff_of_square hd (array_bound_complex (absolute_rows_operator X hd h col) z)

def gapCost149 (ν : ℝ) := forceGapCost ν*(1+1/ν)^2

def symCost149 (ν : ℝ) := (forwardCost ν 1^2+3*ν^4)*gapCost149 ν

theorem diagonal149 : op D≤gapCost149 ν*ε^2 := by
  have g : op Δ≤gapCost149 ν*ε^2 := by
    rw [gapCost149,mul_right_comm]
    exact site_gap_op p a s false false
  apply schur149 _ ((norm_nonneg _).trans g) (diagonal_transpose _)
  intro i
  have u := (energy_op_action (fun i j => (Δ i j:ℂ)) (Pi.single i 1)).trans
    (mul_le_mul_of_nonneg_right g (coeff_nonneg _))
  rw [single_length,mul_one] at u
  simp [Pi.single_apply,mul_ite] at u
  have b : ‖(Δ i i:ℂ)‖≤cLength (fun j => (Δ j i:ℂ)) := by
    apply (sq_le_sq₀ (norm_nonneg _) (coeff_nonneg _)).mp
    rw [c_length_sq,cMass]
    exact single_le_sum (f:=fun j => ‖(Δ j i:ℂ)‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  simpa [diagonal_apply,apply_ite] using b.trans u

/-- Uniform complex Euclidean norms in (149). Neither bound depends
on the slab size or the labels. -/
theorem r17_149_norm (hp : 0<ε) :
    op B≤symCost149 ν*ε ∧ op R≤3*gapCost149 ν^2*ε^4 := by
  have d := diagonal149 (n:=n) (M:=M) p a s
  have g : op Δ≤gapCost149 ν*ε^2 := by
    rw [gapCost149,mul_right_comm]
    exact site_gap_op p a s false false
  have k : op K≤forwardCost ν 1 := by
    apply schur149 _ (zero_le_one.trans (forward_cost_one zero_le_one)) _
      (forward_stiffness_row p zero_le_one a s)
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (physical_Hartree_posDef (n:=n) (M:=M) p zero_le_one a s).isHermitian.eq
  constructor
  · have z := op_add_bound (scale149 (product149 (product149 k g) k) (-ε⁻¹))
      (scale149 d (-3))
    rw [sym149,sub_eq_add_neg,←neg_smul]
    refine le_trans ?_ (z.trans ?_)
    · simp only [Matrix.add_apply,Complex.ofReal_add,le_refl]
    have t : 0≤gapCost149 ν := mul_nonneg (force_gap_cost_nonneg p) (sq_nonneg _)
    rw [abs_neg,abs_inv,abs_of_pos hp,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3)]
    have v := mul_le_mul_of_nonneg_right (show ε≤ν^4 by linarith) (mul_nonneg t a)
    unfold symCost149
    rw [show ε⁻¹*(forwardCost ν 1*(gapCost149 ν*ε^2)*forwardCost ν 1)=
      forwardCost ν 1^2*gapCost149 ν*ε by field_simp]
    linarith only [v]
  · refine (scale149 (product149 d g) (-3)).trans_eq ?_
    rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3)]
    ring

end
end SlabHeat3D.EulerSum
