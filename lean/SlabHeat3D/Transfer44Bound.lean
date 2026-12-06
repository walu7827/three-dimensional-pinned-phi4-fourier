import SlabHeat3D.Transfer44Stack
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

def positionCost44 (ν K : ℝ) := 36*(longRows44 ν K)^5*gapCost44 ν

theorem positionCost44_nonneg (K : ℝ) (h : 0<ν) : 0≤positionCost44 ν K :=
  mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (long_rows44_nonneg _ _) _))
    (gap_cost44_nonneg h)

theorem transfer44_diagonal_bound (hp : 0<ε) :
    diagonalError44 (scaledPosition44 U ν ε) 0≤gapCost44 ν := by
  have b (i : S) : ‖delta44 U ν ε (.inl i) (.inl i)/(ε:ℂ)^2‖≤gapCost44 ν := by
    have e : ‖delta44 U ν ε (.inl i) (.inl i)‖≤cLength (delta44 U ν ε (.inl i)) := by
      apply (sq_le_sq₀ (norm_nonneg _) (coeff_nonneg _)).mp
      rw [c_length_sq,cMass]
      exact single_le_sum (f:=fun j => ‖delta44 U ν ε (.inl i) j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (Sum.inl i : J))
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ (by positivity)]
    exact e.trans (delta44_row p a s i)
  have k := gap_cost44_nonneg p
  apply le_trans _ ((diagonal44_constant (n:=n) (M:=M) (gapCost44 ν)).trans (abs_of_nonneg k)).le
  unfold diagonalError44
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro i _
  simp only [scaledPosition44,Matrix.of_apply,Complex.ofReal_zero,sub_zero,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k]
  exact pow_le_pow_left₀ (norm_nonneg _) (b i) 2

/-- Use the same row estimate with zero comparison diagonal. This bound
has no dependence on the phase or on the approximation tolerance. -/
theorem transfer44_bound (hp : 0<ε) {A : Mat} {K t : ℝ} (k : 0≤K)
    (h : PairBound A K) (ht : 0≤t) :
    size44 (positionTrace44 U (fun i j => delta44 U ν ε i j/(ε:ℂ)^2) A t)≤positionCost44 ν K := by
  have z : positionTrace44 U (scalarPosition44 0) A t=0 := by
    have w (i j : J) : scalarPosition44 0 i j=0 := by cases i <;> cases j <;> simp [scalarPosition44]
    funext i j
    simp [positionTrace44,sameTrace44,w]
  have e := (period44_native p a s 0 k h ht).trans
    (mul_le_mul_of_nonneg_left (transfer44_diagonal_bound p a s hp)
      (mul_nonneg (by norm_num) (pow_nonneg (long_rows44_nonneg _ _) _)))
  rw [traceError44,z,rowGap,sub_zero] at e
  exact e

end
end SlabHeat3D.EulerSum
