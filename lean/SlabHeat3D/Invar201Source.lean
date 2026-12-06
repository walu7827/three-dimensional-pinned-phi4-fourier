import SlabHeat3D.Invar201Time
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "H" => harmonicAction U
local notation "O" => physicalGrade p zero_le_one a U
variable {B : ℝ}

theorem sym_action201 (A : Mat) (x : X) :
    harmonicAction A (symSlots x)=symSlots (harmonicAction A x) := by
  let L := (symMap196 (n:=n) (M:=M) (k:=k+1)).toContinuousLinearMap.restrictScalars ℝ
  have e := L.hasFDerivAt.comp_hasDerivAt 0 (propagate_deriv A x 0)
  have h := propagate_deriv A (symSlots x) 0
  rw [propagate_zero,show (fun t => propagateSlots A t (symSlots x))=
    L ∘ (fun t => propagateSlots A t x) from funext (fun t => propagate_sym_slots A t x)] at h
  rw [propagate_zero] at e
  exact h.unique e

private theorem four201 {x y u v w : ℂ} (h : x-y-u=v) :
    ‖y‖≤‖x+w‖+‖u‖+‖v‖+‖w‖ := by
  have e : y=x+w-u-v-w := by rw [←h]; ring
  rw [e]
  exact (norm_sub_le ..).trans (add_le_add
    ((norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)) le_rfl)

/-- Actual source end of R23 (201). Apply (176) directly, before
time integration. The initial pairing vanishes in these grades. -/
theorem source_parts201 (hn : 0<n) (hb : 0≤B) (hk : 2≤k)
    (small : ε*Real.exp (fullGradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)≤1/10)
    (ξ : ℝ) (y : symmetricTensors J (k+1)) :
    let F := sourceRead (n:=n) (M:=M) ν 1 ε (B*n) ξ
    ‖F (O (H y.val))‖≤cost196 ν B 1 k ε (Real.sqrt (1/((n:ℝ)+1))) (layerSize y.val)+
      |ξ| * ‖F (O y.val)‖ := by
  have ht : 0≤B*(n:ℝ) := by positivity
  have time : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith))
  obtain ⟨A,E,Q,d,h⟩ := full_grade_comparison (n:=n) (M:=M) (k:=k) p zero_le_one a s hn
    (show k+1≤k+3 by omega) le_rfl small
  obtain ⟨u,⟨hu,_,c⟩,_⟩ := h y
  let F := sourceRead (n:=n) (M:=M) ν 1 ε (B*n) ξ
  let L := equilibriumAction (n:=n) (M:=M) ν 1 ε
  let v := harmonicTensor U y
  let r := L (A y)-A v-(ε:ℂ) • u
  have l := temperate_complex_mem p zero_le_one a (action_growth (grade_growth (d.grade y)) ν 1 ε)
  have m := temperate_complex_mem p zero_le_one a (grade_growth (d.grade v))
  have t := temperate_complex_mem p zero_le_one a (grade_growth hu)
  have err := (source_read_bound p zero_le_one a hn ξ ht
    ((l.sub m).sub (t.const_smul (ε:ℂ)))).trans
    (mul_le_mul_of_nonneg_left c (Real.sqrt_nonneg _))
  have id : F (L (A y))-F (A v)-(ε:ℂ)*F u=F r := by
    unfold r F
    rw [source_read_sub p zero_le_one a hn ξ ht (l.sub m) (t.const_smul _),
      source_read_sub p zero_le_one a hn ξ ht l m,source_read_smul]
  have b := four201 (w:=((ξ:ℂ)*Complex.I)*F (A y)) id
  have parts := source_read_parts p zero_le_one a hn ξ ht (grade_growth (d.grade y))
  rw [grade_initial_pair p zero_le_one a hk (d.grade y),sub_zero] at parts
  have le : diagonalStarExponent ν 1≤fullGradeExponent ν 1 :=
    (component_exponent_le p 1).trans (le_add_of_nonneg_right zero_le_one)
  have ep := polar_endpoint_power p a hn (B*n)
    (temperate_complex_mem p zero_le_one a (grade_growth (d.grade y)))
  have power := (grade_star_transfer p zero_le_one a s d (diagonal_star_small le a small) y).2
  have up := physical_read_bound p zero_le_one a hn ξ s ht (k:=k+2)
    (show k+2+1≤k+3 from le_rfl) le_rfl small (raisedTensor U⁻¹ y).property
  rw [physical_grade_eq p zero_le_one a hu] at up
  have raise : layerSize (raisedTensor U⁻¹ y).val≤
      ((k:ℝ)+1)*Real.sqrt ((1/ν^2)^3)*layerSize y.val :=
    direct_raise_size p zero_le_one a s y.val
  change ‖F (O v.val)‖≤_+|ξ| * ‖F (O y.val)‖
  rw [physical_grade_eq p zero_le_one a (d.grade v),physical_grade_eq p zero_le_one a (d.grade y)]
  simp only [cost196,one_mul]
  refine b.trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
  · change ‖sourceRead ν 1 ε (B*n) ξ (equilibriumAction ν 1 ε (A y))+_‖≤_
    unfold F
    rw [parts,mul_div_assoc,norm_mul,port_phase_unit,one_mul]
    exact ep.trans (mul_le_mul_of_nonneg_left power (Real.sqrt_nonneg _))
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a]
    refine mul_le_mul_of_nonneg_left (up.trans ?_) a
    exact mul_le_mul time (mul_le_mul_of_nonneg_left raise (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (layer_size_nonneg _)) (Real.sqrt_nonneg _)
  · refine err.trans (mul_le_mul time ?_ ((Real.sqrt_nonneg _).trans c) (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (pair196 p a s y.val) a) le_rfl) (Real.exp_pos _).le
  · simp

end
end SlabHeat3D.EulerSum
