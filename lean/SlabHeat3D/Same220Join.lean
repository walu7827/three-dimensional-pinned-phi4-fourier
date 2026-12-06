import SlabHeat3D.Same220Static
import SlabHeat3D.Same220Linear
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Y" => ComplexSlots J (k+4)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => Lp ℂ 2 G
local notation "N" => (n:ℝ)
open scoped ContDiff Interval

local notation "C" => (energyDriftMatrix W)ᵀ
local notation "Z₀" => gradeMap213 (k:=k+2) (M:=M) p a s
local notation "L" => ContinuousLinearMap.comp (project220 (M:=M) p a (k+2)) (generatorMap213 (k:=k+2) p a s)
open Fin.CommRing

variable {B : ℝ}
local notation "F" => slabRead (n:=n) (M:=M) ν 1 ε B
local notation "T" => ret218 W B

private theorem sign_same220 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b c d l u v y : E) (m e : ℝ) :
    m • (c+e^2 • b-l)-m • y=
      (m*e^2) • (b-(d-v))-
        (m • (l-(c+e • u+e^2 • d))+(m*e) • u+(m • y+(m*e^2) • v)) := by
  module

/-- Exact pointwise regrouping in E_k before (205). -/
theorem regroup_same220 (P Q : RealPoly211) (x : Y) (y : H) :
    N • (Z₀ (slots203 x (drift214 W ε P Q))-L x)-N • y=
      (N*ε^2) • Z₀ (slots203 x (board211 P Q C-localMatrix203 W (2*B)))-
        (N • residual_same220 p a s x+(N*ε) • Z₀ (same218 W (k+1) x)+
          (N • y+(N*ε^2) • Z₀ (slots203 x T))) := by
  have act (D : Matrix J J ℝ) : grade214 D (k+3) x=slots203 x D := rfl
  simp only [residual_same220,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,act,drift214,
    ←local_return218,map_add,map_sub,map_smul]
  exact sign_same220 _ _ _ _ _ _ _ _ _

/-- The second line of (220) up to the open-board matrix. -/
theorem join_same220 (hn : 0<n) (hb : 0≤B) (P Q : RealPoly211)
    {x : ℝ → Y} (cx : Continuous x) {y : ℝ → H} (cy : ContinuousOn y (Icc 0 B)) :
    ‖F (fun r => N • (Z₀ (slots203 (x r) (drift214 W ε P Q))-L (x r))-N • y r)-
      (N*ε^2) • F (fun r => Z₀ (slots203 (x r) (board211 P Q C-localMatrix203 W (2*B))))‖≤
      ‖N • F (residual_same220 p a s ∘ x)‖+
      ‖(N*ε) • read218 p a s B (same218 W (k+1) ∘ x)‖+
      ‖N • F y+(N*ε^2) • F (fun r => Z₀ (slots203 (x r) T))‖ := by
  have c (D : Matrix J J ℝ) : Continuous (fun r => Z₀ (slots203 (x r) D)) :=
    (Z₀).continuous.comp ((grade214 D (k+3)).continuous.comp cx)
  exact four_clock220 p a hn hb (c _) ((residual_same220 p a s).continuous.comp cx)
    ((Z₀).continuous.comp ((same218 W (k+1)).continuous.comp cx)) (c T) cy
    (funext fun r => regroup_same220 p a s P Q (x r) (y r))

end
end SlabHeat3D.EulerSum
