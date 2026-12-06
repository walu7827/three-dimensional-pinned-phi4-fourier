import SlabHeat3D.Join199Return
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

variable (B : ℝ)
local notation "R₀" => growingWindows B n
local notation "w₀" => fun η => paperWeights R₀ (fun _ => 1) (η/n)

local notation "Late" => LatePhaseZero (fun _ => 1) n (B*n)
variable (x : ℝ → ComplexSlots (SlabCoord (Site n M)) 2)
    (hx : ∀ v,LatePhaseZero (fun _ => 1) n (B*n) (fun η => x η v))

include hx in
theorem path_late199 (j : ℕ) (q : Path191 j) (v : Fin (layerPred j+1) → J) :
    Late (fun η => v191 U B (η/n) (x η) j q v) := by
  induction j with
  | zero => exact hx v
  | succ j ih =>
    let u : Path191 j × Fin (layerPred j+1) := q
    let y := fun η => rise191 U (v191 U B (η/n) (x η) j u.1) u.2
    have h (z) : Late (fun η => y η z) := by
      simp only [y,rise191,Pi.neg_apply,rawRise,sum_apply,attachThree,attachLeg,
        complexMomentumSlice,Function.comp_apply]
      conv => arg 4; ext η; rw [←neg_one_mul]
      apply LatePhaseZero.scale
      apply late_phase_sum
      intro i _
      exact (((ih u.1 _).scale _).scale _).scale _
    let w := fun t => if j=0 then (1:ℂ) else ((1-t/R₀ j:ℝ):ℂ)
    have c : Continuous w := by unfold w; split <;> fun_prop
    have m : MemLp w 2 (volume.restrict (Icc 0 (R₀ j))) := by
      rw [memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable]
      exact (c.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have e (ξ) : paperWeights R₀ (fun _ => 1) ξ j=fun t => w t*portPhase ξ t := by
      funext t; by_cases z : j=0 <;> simp [paperWeights,w,trianglePhase,z]
    change Late (fun η => ((Real.sqrt n:ℂ)⁻¹)*
      layerIntegral U (R₀ j) (w₀ η j) (y η) v)
    dsimp only
    simp_rw [e]
    exact (late_layer U h m v).scale _

include hx in
theorem back_late199 (hn : 0<n) (j : ℕ) (hj : 0<j) (v : Fin (layerPred j+1) → J) :
    Late (fun η => back199 p a s B η (x η) j v) := by
  let z := (Real.sqrt n:ℂ)⁻¹
  have ne : z≠0 := inv_ne_zero (by exact_mod_cast (Real.sqrt_pos_of_pos (by positivity : 0<(n:ℝ))).ne')
  let pr : ComplexSlots J (layerPred j+1) →ₗ[ℂ] ℂ := LinearMap.proj v
  let f := pr.comp (return197 (k:=layerPred j) U true (Equiv.refl _))
  let g := fun q η => f (v191 U B (η/n) (x η) (j+1) q)
  have h := late_phase_sum univ g (fun q _ =>
    late_linear (path_late199 p a s B x hx (j+1) q) f)
  have eq (η) : back199 p a s B η (x η) j v=
      (-(z*z^j))⁻¹*(∑ q,g q η) := by
    have t := congrArg (fun y : ComplexSlots J (layerPred j+1) => y v) (return_integral197 U B (η/n) (x η) j hj)
    change _=z*(-(z^j*back199 p a s B η (x η) j v)) at t
    simp only [sum_apply] at t
    have u : -(z*z^j)*back199 p a s B η (x η) j v=∑ q,g q η :=
      (show -(z*z^j)*back199 p a s B η (x η) j v=
        z*(-(z^j*back199 p a s B η (x η) j v)) by ring).trans t.symm
    rw [←u,inv_mul_cancel_left₀ (neg_ne_zero.mpr (mul_ne_zero ne (pow_ne_zero _ ne)))]
  simp_rw [eq]
  exact h.scale _

end
end SlabHeat3D.EulerSum
