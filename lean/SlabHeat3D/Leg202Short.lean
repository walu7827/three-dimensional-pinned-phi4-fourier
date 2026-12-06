import SlabHeat3D.Leg202Loss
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
local notation "P" => propMatrix192

/-- Size-independent modulus on 0 ≤ t ≤ R after inserting (201). -/
def error202 (n : ℕ) (η R : ℝ) :=
  let e := R*((Real.sqrt n)⁻¹+|η/n|)
  Real.sqrt (2*e)+e

theorem error_limit202 (η R : ℝ) : Tendsto (fun n => error202 n η R) atTop (𝓝 0) := by
  have q : Tendsto (fun n : ℕ => η/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have u := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have e := (u.add q.abs).const_mul R
  simpa [error202,Function.comp_def] using (e.const_mul 2).sqrt.add e

theorem short202 {η R b t : ℝ} (ht : t ∈ Icc (0:ℝ) R) (h : Fin (k+1)) (x : X)
    (hx : tensorEstimate201 U η x b) :
    layerSize (rest202 U t h x-leg194 (P U t)ᵀ h x)≤error202 n η R*b := by
  let d := R*((Real.sqrt n)⁻¹+|η/n|)
  have bp := (layer_size_nonneg x).trans hx.1
  have rp := ht.1.trans ht.2
  have dp : 0≤d := by unfold d; positivity
  have e : layerSize (propagateSlots U t x-x)≤d*b := by
    rw [show d*b=R*(((Real.sqrt n)⁻¹+|η/n|)*b) from mul_assoc ..]
    exact (move201 p a s ht.1 x).trans (mul_le_mul ht.2 hx.2 (layer_size_nonneg _) rp)
  refine (replace202 p a s ht.1 h x).trans ?_
  change _≤(Real.sqrt (2*d)+d)*b
  rw [add_mul,←Real.sqrt_sq bp,←Real.sqrt_mul (by positivity),Real.sqrt_sq bp]
  refine add_le_add (Real.sqrt_le_sqrt ?_) e
  rw [show 2*d*b^2=2*b*(d*b) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hx.1 (by norm_num)) e (layer_size_nonneg _) (by positivity)

end
end SlabHeat3D.EulerSum
