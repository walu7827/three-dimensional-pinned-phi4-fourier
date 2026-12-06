import SlabHeat3D.Tail221Error
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable {B : ℝ}

local notation "G" => gibbs n M ν 1 ε
local notation "Y" => Lp ℂ 2 G
local notation "V" => slabVolume n M
local notation "Z" => gradeMap213 (M:=M) p a s
local notation "L" => generatorMap213 (M:=M) p a s
local notation "R" => project220 (M:=M) p a
local notation "T" => ComplexSlots J (k+4)
local notation "E" => Real.exp (fullGradeExponent ν 1*(((k+4:ℕ):ℝ)+1)^4)

def sameMap221 (P Q : RealPoly211) (d : ℝ) : T →L[ℝ] Y :=
  (Z).comp ((n:ℝ) • grade214 (drift214 W ε P Q) (k+3)-d • ContinuousLinearMap.id ℝ T)-
    (n:ℝ) • (R (k+2)).comp L

def lowerMap221 : T →L[ℝ] Y := (n:ℝ) • (R k).comp L

/-- Bounds are indexed by the input grade, even for the descent. -/
def cost221 (ν H A d b v : ℝ) (k : ℕ) :=
  Real.exp (fullGradeExponent ν 1*(((k+4:ℕ):ℝ)+1)^4)*(H*b+H^2*v)+
    Real.sqrt (2*((k+4).factorial:ℝ))*(H^2*((k+4:ℕ):ℝ)*(A*v)+d*v)

theorem scaled_error221 (hn : 0<n) (small : ε*E≤1/10)
    {H b v : ℝ} (scale : ε*Real.sqrt n≤H) (bp : 0≤b)
    (x : T) (read : reads215 W 0 x b) (size : layerSize x≤v) :
    let e := E*(H*b+H^2*v)
    ‖(n:ℝ) • (Z (harmonicAction W x)-R (k+2) (L x))‖/Real.sqrt V≤e ∧
    ‖lowerMap221 p a s x‖/Real.sqrt V≤e := by
  have np : 0≤(n:ℝ) := by positivity
  have t : (n:ℝ)*ε^2≤H^2 := by
    have q := pow_le_pow_left₀ (mul_nonneg a (Real.sqrt_nonneg _)) scale 2
    rw [mul_pow,Real.sq_sqrt np,mul_comm] at q
    exact q
  have e : (n:ℝ)*(ε*(b/Real.sqrt n))≤H*b := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right scale bp)
    have r : Real.sqrt n≠0 := by positivity
    field_simp
    rw [Real.sq_sqrt np]; ring
  have h : (n:ℝ)*(E*(ε*(b/Real.sqrt n)+ε^2*layerSize x))≤E*(H*b+H^2*v) := by
    rw [mul_left_comm,mul_add,←mul_assoc (n:ℝ) (ε^2)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add e (mul_le_mul t size (layer_size_nonneg _) (sq_nonneg _))) (Real.exp_pos _).le
  obtain ⟨u,w⟩ := projected221 p a s hn small x bp read
  change _ ∧ ‖(n:ℝ) • R k (L x)‖/Real.sqrt V≤_
  rw [norm_smul,norm_sub_rev,norm_smul,Real.norm_of_nonneg np,mul_div_assoc,mul_div_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left u np).trans h,(mul_le_mul_of_nonneg_left w np).trans h⟩

end
end SlabHeat3D.EulerSum
