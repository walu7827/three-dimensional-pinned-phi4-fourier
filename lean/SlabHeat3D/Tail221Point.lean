import SlabHeat3D.Tail221Blocks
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

local notation "V" => slabVolume n M
local notation "Z" => gradeMap213 (M:=M) p a s
local notation "L" => generatorMap213 (M:=M) p a s
local notation "R" => project220 (M:=M) p a
local notation "T" => ComplexSlots J (k+4)
local notation "D" => (energyDriftMatrix W)ᵀ
local notation "E" => Real.exp (fullGradeExponent ν 1*(((k+4:ℕ):ℝ)+1)^4)

theorem block_cost221 (hn : 0<n) (small : ε*E≤1/10)
    (P Q : RealPoly211) {H A d b v : ℝ} (scale : ε*Real.sqrt n≤H)
    (op : ‖board211 P Q D‖≤A) (dp : 0≤d) (bp : 0≤b) (vp : 0≤v)
    (x : T) (read : reads215 W 0 x b) (size : layerSize x≤v) :
    ‖sameMap221 p a s P Q d x‖/Real.sqrt V≤cost221 ν H A d b v k ∧
    ‖lowerMap221 p a s x‖/Real.sqrt V≤cost221 ν H A d b v k := by
  obtain ⟨u,w⟩ := scaled_error221 p a s hn small scale bp x read size
  have ap := (norm_nonneg _).trans op
  have t : (n:ℝ)*ε^2≤H^2 := by
    have q := pow_le_pow_left₀ (mul_nonneg a (Real.sqrt_nonneg _)) scale 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm] at q
    exact q
  let y := ((n:ℝ)*ε^2) • slots203 x (board211 P Q D)-d • x
  have e : sameMap221 p a s P Q d x=
      (n:ℝ) • (Z (harmonicAction W x)-R (k+2) (L x))+Z y := by
    change Z ((n:ℝ) • slots203 x (drift214 W ε P Q)-d • x)-(n:ℝ) • R (k+2) (L x)=_
    have eq : slots203 x D=harmonicAction W x := harmonic_grade219 W x
    simp only [drift214,y,map_add,map_sub,map_smul,eq,smul_add,smul_sub,smul_smul]
    abel
  have f : layerSize y≤H^2*((k+4:ℕ):ℝ)*(A*v)+d*v := by
    refine (sub_size194 ..).trans (add_le_add ?_ ?_)
    · rw [real_size219 _ (by positivity),mul_assoc (H^2)]
      refine mul_le_mul t ?_ (layer_size_nonneg _) (sq_nonneg _)
      exact (slots_size219 ..).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul op size (layer_size_nonneg _) ap) (Nat.cast_nonneg _))
    · rw [real_size219 d dp]
      exact mul_le_mul_of_nonneg_left size dp
  refine ⟨?_,w.trans (le_add_of_nonneg_right (by positivity))⟩
  rw [e]
  refine (div_le_div_of_nonneg_right (norm_add_le ..) (Real.sqrt_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add u ((grade_size213 p a s le_rfl small y).trans
    (mul_le_mul_of_nonneg_left f (Real.sqrt_nonneg _)))

end
end SlabHeat3D.EulerSum
