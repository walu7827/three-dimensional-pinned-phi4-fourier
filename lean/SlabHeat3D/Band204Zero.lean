import SlabHeat3D.Band204Small
import SlabHeat3D.Band204Face
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option quotPrecheck false
variable {ν η b : ℝ}

local notation "W" => Board204 ν η b
local notation "R" => fun u : W => hartreeEnergyRoot u.n u.M u.p zero_le_one u.a u.s
local notation "C" => fun u : W => (energyDriftMatrix (R u))ᵀ
local notation "L" => comap (fun u : W => u.n) atTop

/-- Every fixed time derivative at zero vanishes on both momentum faces.
The same threshold works for all choices of the marked leg. -/
theorem zero204 (r : ℕ) :
    Small204 (fun u : W => mom204 (mask204 0)*C u^r) := by
  rw [small_iff204]
  intro δ hd
  have cp := zero_le_one.trans (drift_cost_one (ν:=ν) (g:=1) zero_le_one)
  obtain ⟨μ,mp,w⟩ := jets204 (fun j => driftCost ν 1^j*|b|) (fun j => by positivity) r hd
  have ep : 0<μ/(|b|+1) := by positivity
  have lim : Tendsto (fun u : W => u.n) L atTop := tendsto_comap
  filter_upwards [lim.eventually (eventually_gt_atTop 0),lim.eventually (short201 η b 1 ep)] with u hn v
  let A := mom204 (mask204 0 : Matrix (Site u.n u.M) (Site u.n u.M) ℝ)
  let f := fun j : ℕ => fun t => pack204 (leg194 (A*C u^j*propMatrix192 (R u) t) u.h u.x)
  have e : (∫ t in (0:ℝ)..1,‖f 0 t‖^2)<μ := by
    simp only [f,pow_zero,mul_one]
    refine (dissipation_bound204 u.p u.a u.s hn u.h u.x).trans_lt ?_
    have z := v u.M u.p u.a u.s u.k u.x u.hx 1 ⟨zero_le_one,le_rfl⟩
    rw [lt_div_iff₀ (by positivity)] at z
    rw [mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (u.hx.1.trans ((le_abs_self b).trans (by linarith : |b|≤|b|+1))) (layer_size_nonneg _)) z
  have z := w _ f (face_deriv204 u.p u.a u.s u.h u.x)
    (face_bound204 u.p u.a u.s u.h u.x u.hx) e 0 ⟨le_rfl,by positivity⟩
  simpa only [f,A,prop_zero204,mul_one,pack_norm204] using z

end
end SlabHeat3D.EulerSum
