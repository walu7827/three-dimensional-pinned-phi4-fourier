import SlabHeat3D.Invar201Source
import SlabHeat3D.Invar201Tensor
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
local notation "X" => ComplexSlots J (k+1)
local notation "H" => harmonicAction U
variable {B : ℝ}

private theorem cost201 (hn : 0<n) {D L : ℝ} (hd : 1≤D) (hl : 0≤L)
    (ha : 0≤ε) (he : ε≤1) (h : ε*Real.sqrt n≤D) :
    cost196 ν B 1 k ε (Real.sqrt (1/((n:ℝ)+1))) L ≤
      (Real.sqrt n)⁻¹*(D*cost196 ν B 1 k 1 1 1*L) := by
  let d := (Real.sqrt n)⁻¹
  have pos : 0<Real.sqrt n := by positivity
  have t : ε≤d*D := by rw [mul_comm d,←div_eq_mul_inv]; exact (le_div_iff₀ pos).mpr h
  have u : ε^2≤d*D := (pow_two ε).le.trans ((mul_le_of_le_one_right ha he).trans t)
  have v : Real.sqrt (1/((n:ℝ)+1))≤d*D := by
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one]
    refine (one_div_le_one_div_of_le pos
      (Real.sqrt_le_sqrt (show (n:ℝ)≤n+1 by linarith))).trans ?_
    rw [one_div]
    exact le_mul_of_one_le_right (inv_nonneg.mpr pos.le) hd
  unfold cost196
  calc
    _ ≤ (d*D)*(Real.sqrt (2*((k+1).factorial:ℝ))*(1*L))+
        (d*D)*(Real.sqrt B*(Real.sqrt (2*((k+3).factorial:ℝ))*
          (((k:ℝ)+1)*Real.sqrt ((1/ν^2)^3)*(1*L))))+
        Real.sqrt B*(Real.exp (fullGradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)*
          ((d*D)*(readingScale ν^2*(1*L))+(d*D)*(1*L))) := by gcongr
    _ = _ := by dsimp [d]; ring

def dualCost201 (ν B D : ℝ) (k : ℕ) :=
  max (D*cost196 ν B 1 k 1 1 1) (readCost196 B (k+1))

/-- Both dual norms in (201), tested on arbitrary ordered tensors.
This allows a marked leg in (207) before symmetrizing the readout. -/
theorem dual201 (hn : 0<n) (hb : 0≤B) (hk : 2≤k) {D : ℝ} (hd : 1≤D)
    (he : ε≤1) (h : ε*Real.sqrt n≤D)
    (sm : ∀ i ∈ ({k,k+2} : Finset ℕ),ε*Real.exp
      (fullGradeExponent ν 1*(((i+1:ℕ):ℝ)+1)^4)≤1/10)
    (η : ℝ) (x : X) :
    let b := dualCost201 ν B D k*layerSize x
    ‖bracket196 p a s B η x‖≤b ∧
      ‖bracket196 p a s B η (H x)‖≤((Real.sqrt n)⁻¹+|η/n|)*b := by
  let y : symmetricTensors J (k+1) := ⟨_,sym_mem196 x⟩
  have u := read_bound199 p a s hn hb η (sm k (by simp)) y.val
  have d := source_parts201 p a s hn hb hk (sm (k+2) (by simp)) (η/n) y
  have q : 0≤dualCost201 ν B D k :=
    le_trans (show 0≤readCost196 B (k+1) from mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (le_max_right ..)
  have r := mul_le_mul_of_nonneg_left (sym_layer_size x) q
  constructor
  · exact u.trans ((mul_le_mul_of_nonneg_right (le_max_right ..) (layer_size_nonneg _)).trans r)
  · unfold bracket196
    rw [←sym_action201]
    exact d.trans ((add_le_add (cost201 hn hd (layer_size_nonneg y.val) a he h)
      (mul_le_mul_of_nonneg_left u (abs_nonneg _))).trans
        ((two_rates201 (by positivity) (abs_nonneg _) (layer_size_nonneg _)).trans
          (mul_le_mul_of_nonneg_left r (by positivity))))

end
end SlabHeat3D.EulerSum
