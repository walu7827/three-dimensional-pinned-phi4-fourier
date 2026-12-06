import SlabHeat3D.CoincidentExchange
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
open Matrix
local notation "Δ" => gap149 U ν ε
local notation "Quad" => J → J → ℂ
local notation "P" => native44 U
local notation "castM" => (fun T : Root => fun i j => (T i j:ℂ))
local notation "hrow" => fun A t v => rowJoin (P A t v) (cov44 U)
local notation "mom" => fun A t v => returnMomentum (P A t v)

private theorem rows150 {A : Quad} {d t : ℝ} (k : 0≤d) (h : PairBound A d)
    (ht : 0≤t) (v : Fin 4) (i : S) :
    cLength ((mom) A t v i)≤longRows44 ν d ∧
    cLength (q149 (P A t v) i)≤longRows44 ν d ∧
    cLength ((hrow) A t v i)≤longRows44 ν d^2 := by
  obtain ⟨u,r⟩ := long44_rows p a s k h t ht
  have b := long_rows44_nonneg ν d
  have f := return_frame_column (return_frame_flip b (u v)) i
  refine ⟨le_trans ?_ f,le_trans ?_ f,?_⟩
  · apply Real.sqrt_le_sqrt
    rw [cMass,cMass,Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
  · apply Real.sqrt_le_sqrt
    rw [cMass,cMass,Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  · rw [sq]
    exact (r _).trans (mul_le_mul_of_nonneg_left f b)

private theorem pair150 {X : Root} {d u v : ℝ} {x y : S → ℂ}
    (h : ‖energyOp (castM X)‖≤d) (a : cLength x≤u) (b : cLength y≤v) :
    ‖cPair (castM X) x y‖≤d*u*v := by
  have e : ReturnFrame (castM X) d := by
    intro z
    simpa only [mul_comm] using (energy_op_action (castM X) z).trans
      (mul_le_mul_of_nonneg_right h (coeff_nonneg _))
  have d0 := (norm_nonneg _).trans h
  exact (row_frame_pair e x y).trans (mul_le_mul (mul_le_mul_of_nonneg_left a d0) b
    (coeff_nonneg _) (mul_nonneg d0 ((coeff_nonneg _).trans a)))

/-- Pointwise domination in (150) and the discarded matrix term in
(149). The two remaining rows have not been estimated entrywise. -/
theorem r17_150_bounds (hp : 0<ε) {A : Quad} {d t : ℝ} (k : 0≤d) (h : PairBound A d)
    (ht : 0≤t) (v w : Fin 4) (i : S) :
    let L := longRows44 ν d
    let f := primitive150 U K Δ ε A v w i
    ‖f t‖+‖deriv f t‖≤symCost149 ν*(L^4+2*L^3)*ε ∧
    ‖error150 Δ (P A t v) (P A t w) i‖≤3*gapCost149 ν^2*L^2*ε^4 := by
  intro L f
  obtain ⟨u,_,y⟩ := rows150 p a s k h ht v i
  obtain ⟨r,z,b⟩ := rows150 p a s k h ht w i
  obtain ⟨j,e⟩ := r17_149_norm (n:=n) (M:=M) p a s hp
  constructor
  · dsimp only [f]
    rw [(r17_150 p a s A v w i t).deriv,norm_neg]
    exact (add_le_add (pair150 j y b) ((norm_add_le _ _).trans
      (add_le_add (pair150 j u b) (pair150 j y r)))).trans_eq (by unfold L; ring)
  · exact (pair150 e u z).trans_eq (by unfold L; ring)

end
end SlabHeat3D.EulerSum
