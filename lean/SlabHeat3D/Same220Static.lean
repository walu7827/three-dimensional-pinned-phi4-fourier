import SlabHeat3D.Same220Project
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Y" => ComplexSlots J (k+4)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => Lp ℂ 2 G
local notation "V" => slabVolume n M
open scoped ContDiff Interval

local notation "C" => (energyDriftMatrix W)ᵀ
local notation "A" => ((6:ℝ) • kernel197 W 0 false)
local notation "M₀" => (-(star194 W ν ε*C))
local notation "Z₀" => gradeMap213 (k:=k+2) (M:=M) p a s
local notation "L" => ContinuousLinearMap.comp (project220 (M:=M) p a (k+2)) (generatorMap213 (k:=k+2) p a s)
open Fin.CommRing

/-- The R24 replacement of the same-leg term by 6 K_q. At zero
coupling the entire weighted difference vanishes. -/
theorem static_same220 {D : ℝ} (x : Y) (hx : layerSize x≤D) :
    layerSize (ε^2 • slots203 x (M₀-A))≤
      ε^2*(ε*(((k+4:ℕ):ℝ)*staticCost203 ν*D)) := by
  rw [real_size219 _ (sq_nonneg _)]
  rcases a.eq_or_lt with h|h
  · simp only [show ε^2=0 by rw [←h]; norm_num,zero_mul,le_refl]
  refine mul_le_mul_of_nonneg_left ((slots_size219 _ _).trans ?_) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (static_matrix203 p a s h).2 hx (layer_size_nonneg _)
      (mul_nonneg a (static_pos203 ν))) (Nat.cast_nonneg _)).trans_eq ?_
  ring

/-- Time-independent residual in Gibbs L², so the same bound
controls the derivative without differentiating Gram witnesses. -/
def residual_same220 : Y →L[ℝ] H :=
  L-(Z₀).comp (grade214 C (k+3)+ε • same218 W (k+1)+ε^2 • grade214 A (k+3))

theorem bound_same220 (hn : 0<n)
    (small : ε*Real.exp (fullGradeExponent ν 1*(((k+4:ℕ):ℝ)+1)^4)≤1/10)
    {o E q} (diag : DiagonalGradeEstimate (k:=k+3) W ν 1 ε (radius195 ν 1 (k+1)) o E q)
    (x : symmetricTensors J (k+4)) {D u : ℝ} (hx : layerSize x.val≤D)
    (b : layerSize ((q x).val-harmonicAction W x.val-(3*(ε:ℂ)) • selectedDrift W W⁻¹ x.val-
      (ε:ℂ)^2 • massShift194 (star194 W ν ε) W x.val)≤ε^2*u) :
    ‖residual_same220 p a s x.val‖/Real.sqrt V≤
      Real.sqrt (2*((k+4).factorial:ℝ))*(ε^2*(u+ε*(((k+4:ℕ):ℝ)*staticCost203 ν*D))) := by
  have act : grade214 A (k+3) x.val=slots203 x.val A := rfl
  simp only [residual_same220,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,act]
  rw [projected_same220 p a s hn diag,harmonic_grade219,same_eq218,←map_sub]
  refine (grade_size213 (k:=k+2) p a s le_rfl small _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have eq : massShift194 (star194 W ν ε) W x.val=slots203 x.val M₀ := by
    rw [map_neg]; rfl
  rw [eq,show (ε:ℂ)^2=((ε^2:ℝ):ℂ) by simp,Complex.coe_smul,
    mul_comm (3:ℂ),←smul_smul (ε:ℂ) (3:ℂ),Complex.coe_smul] at b
  rw [mul_add (ε^2)]
  refine le_trans ?_ (add_le_add b (static_same220 p a s x.val hx))
  rw [map_sub,smul_sub]
  exact (le_of_eq (congrArg layerSize (by abel))).trans (add_size202 _ _)

end
end SlabHeat3D.EulerSum
