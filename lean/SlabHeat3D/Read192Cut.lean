import SlabHeat3D.Read192Layer
import SlabHeat3D.Read192Short
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord S

open MeasureTheory
variable {k : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)

variable {B C : ℝ} (hn : 0<n) (hb : 0<B) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) ((B+1)*n),positionMaximum (hartreeEnergyRoot n M p zero_le_one a s)
      (hartreeEnergyRoot n M p zero_le_one a s)⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))

include hn hb hc decay in
theorem cut192 (ξ : ℝ) (x : ComplexSlots J 2) {A : ℝ} (ax : layerSize x≤A)
    (j : ℕ) (t : Path191 (j+1)) (sh : Sh)
    (e : MarkLayout (layerPred j+3) (layerPred j+1)) (mix : mixed192 e) (c : Fin 2 → Bool)
    {D : ℝ} (hd : 0≤D) :
    Real.sqrt n*size193 sh U 0 e c (v191 U B ξ x (j+1) t)≤
      (∫ u in Icc (0:ℝ) D,size193 sh U 0 e c (propagateSlots U u (u191 U B ξ x j t)))+
      cost193 ν C B (j+1)*A*delay193 D := by
  let r := growingWindows B n
  let w := paperWeights r (fun _ => 1) ξ j
  let X := u191 U B ξ x j t
  have hw := paper_weight_mem (R:=r) ξ (memLp_const (1:ℂ)) j
  have short := short192 sh U e c X hw (window193 hb hn j ξ).2.2.2 D
  obtain ⟨l,hit,_⟩ := mix
  have late := late193_le p a s sh hn hb hc decay ξ x j t e ⟨l,hit⟩ c hd
  have sn : 0<Real.sqrt n := by positivity
  have cancel (y : ComplexSlots J (layerPred j+3)) :
      Real.sqrt n*size193 sh U 0 e c ((Real.sqrt n : ℂ)⁻¹ • y)=size193 sh U 0 e c y := by
    rw [size193_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sn,mul_inv_cancel_left₀ sn.ne']
  change Real.sqrt n*size193 sh U 0 e c ((Real.sqrt n : ℂ)⁻¹ • layerIntegral U (r j) w X)≤_
  rw [cancel]
  unfold late193 at late
  dsimp only at late
  rw [cancel] at late
  exact short.trans (add_le_add le_rfl (late.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ax (cost193_nonneg hc _ _ _)) (delay193_pos hd).le)))

end
end SlabHeat3D.EulerSum
