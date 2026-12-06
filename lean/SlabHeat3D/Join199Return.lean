import SlabHeat3D.Join199Scale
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

variable (B : ℝ)
local notation "R₀" => growingWindows B n
local notation "w₀" => fun η => paperWeights R₀ (fun _ => 1) (η/n)

local notation "Y₀" => fun η => layerY U R₀ (w₀ η)

/-- The propagated one-body integral retained in (199), including
propagation on all untouched legs. -/
def back199 (η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :=
  ∫ t in Icc (0:ℝ) (R₀ j),w₀ η j t • action197 U t true (Y₀ η x j)

def tripleGap199 (η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :=
  (mult197 (layerPred j) • return197 U true (Equiv.refl _) (Y₀ η x (j+1)))+
    (6:ℂ) • back199 p a s B η x j

theorem triple_eq199 (hn : 0<n) (η : ℝ) (x : ComplexSlots J 2) (j : ℕ) (hj : 0<j) :
    let y := v191 U B (η/n) x (j+1)
    layerSize (tripleGap199 p a s B η x j)/(Real.sqrt n)^j=
      ‖mult197 (layerPred j)‖*(Real.sqrt n*layerSize
        (return197 U true (Equiv.refl _) (symSlots (∑ t,y t))-kept197 U true y)) := by
  intro y
  have sn : (Real.sqrt n:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos_of_pos (by positivity : 0<(n:ℝ))).ne'
  have norm : ‖(Real.sqrt n:ℂ)‖=Real.sqrt n := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have e : (Real.sqrt n:ℂ) • (mult197 (layerPred j) •
      (return197 U true (Equiv.refl _) (symSlots (∑ t,y t))-kept197 U true y))=
      ((Real.sqrt n:ℂ)⁻¹)^j • tripleGap199 p a s B η x j := by
    unfold y
    rw [smul_sub,kept_six197,propagated191,map_smul,return_integral197 _ _ _ _ j hj,
      smul_sub,smul_comm (Real.sqrt n:ℂ) (6:ℂ),smul_inv_smul₀ sn,
      smul_comm (Real.sqrt n:ℂ) (mult197 _),pow_succ',←smul_smul,smul_inv_smul₀ sn,
      smul_neg,sub_neg_eq_add,smul_comm (mult197 _) (((Real.sqrt n:ℂ)⁻¹)^j),
      smul_comm (6:ℂ) (((Real.sqrt n:ℂ)⁻¹)^j),←smul_add]
    rfl
  have h := congrArg layerSize e
  simp only [smul_layer_size,norm_pow,norm_inv,norm,inv_pow,inv_mul_eq_div] at h
  exact h.symm.trans (mul_left_comm _ _ _)

end
end SlabHeat3D.EulerSum
