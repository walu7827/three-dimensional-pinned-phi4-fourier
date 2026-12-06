import SlabHeat3D.Invar201Parts
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "H" => harmonicAction U
local notation "z" => ((Real.sqrt n:ℂ)⁻¹)
variable {B : ℝ}
local notation "R₀" => growingWindows B n
local notation "w₀" => fun ξ => paperWeights R₀ (fun _ => 1) ξ

theorem two_rates201 {u v d r L : ℝ} (hd : 0≤d) (hr : 0≤r) (hl : 0≤L) :
    d*(u*L)+r*(v*L)≤(d+r)*(max u v*L) := by
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left ..) hl) hd)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right ..) hl) hr)

def tensorCost201 (ν B C : ℝ) (j : ℕ) :=
  let K := threeCost ν C*Real.sqrt (B+1)
  let N := (Fintype.card (Path191 (j+1)):ℝ)
  max (2*(N*(Real.sqrt ((1/ν^2)^3)*K^j))) (N*K^(j+1))

theorem tensor201 (hn : 0<n) (hb : 0<B) {C : ℝ} (hc : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) ((B+1)*n),positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) :
    let v := (slabV195 U B ξ x j).val
    let b := tensorCost201 ν B C j*layerSize x
    layerSize v≤b ∧ layerSize (H v)≤((Real.sqrt n)⁻¹+|ξ|)*b := by
  let K := threeCost ν C*Real.sqrt (B+1)
  let N := (Fintype.card (Path191 (j+1)):ℝ)
  let D := Real.sqrt ((1/ν^2)^3)
  have v := v191_bound p a s hn hb hc decay ξ x
  have y := layer195 U B ξ x j (v (j+1))
  have u : layerSize (z^j • nextLayerX U R₀ (w₀ ξ) x j)≤N*(D*(K^j*layerSize x)) := by
    rw [←(normalized191 U B ξ x j).2]
    refine (sym_layer_size _).trans ((sum_size198 _).trans ?_)
    have h (t : Path191 (j+1)) : layerSize (u191 U B ξ x j t)≤D*(K^j*layerSize x) := by
      let q : Path191 j × Fin (layerPred j+1) := t
      exact (rise191_size p a s (v191 U B ξ x j q.1) q.2).trans
        (mul_le_mul_of_nonneg_left (v j q.1) (Real.sqrt_nonneg _))
    simpa only [card_univ,nsmul_eq_mul] using
      sum_le_card_nsmul univ _ _ (fun t _ => h t)
  constructor
  · exact y.trans ((mul_assoc ..).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (layer_size_nonneg _)))
  · refine (tensor_parts201 p a s hn hb ξ x j).trans ((add_le_add
      (mul_le_mul_of_nonneg_left u (by positivity))
      (mul_le_mul_of_nonneg_left y (abs_nonneg _))).trans ?_)
    rw [mul_comm 2, mul_assoc]
    simpa only [mul_assoc] using two_rates201 (u:=2*(N*(D*K^j))) (v:=N*K^(j+1))
      (d:=(Real.sqrt n)⁻¹) (by positivity) (abs_nonneg ξ) (layer_size_nonneg x)

end
end SlabHeat3D.EulerSum
