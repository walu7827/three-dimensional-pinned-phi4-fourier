import SlabHeat3D.Down218Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "N" => (n:ℝ)
variable {B : ℝ}

local notation "G" => Matrix J J ℝ

theorem harmonic_grade219 (U : Mat) (x : X) :
    grade214 (energyDriftMatrix U)ᵀ k x=harmonicAction U x := by
  change slots203 x (energyDriftMatrix U)ᵀ=_
  funext t
  change (∑ i,leg194 (energyDriftMatrix U)ᵀ i x) t=_
  rw [Finset.sum_apply]
  rfl

theorem real_size219 (r : ℝ) (rp : 0≤r) (x : X) :
    layerSize (r • x)=r*layerSize x := by
  rw [←Complex.coe_smul,smul_layer_size,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rp]

theorem slots_size219 (A : G) (x : X) :
    layerSize (slots203 x A)≤((k+1:ℕ):ℝ)*(‖A‖*layerSize x) := by
  change layerSize (∑ i,leg194 A i x)≤_
  refine (sum_size198 _).trans ?_
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul univ _ _ (fun i _ => leg_size202 A i x)

/-- Isolate the harmonic sum in (214). The forcing is the input or the
actual preceding rise. The polynomial costs nε², the rise costs nε. -/
theorem equation219 (U : Mat) (ε : ℝ) (P Q : RealPoly211) (hn : 0<n)
    {b L d D E A : ℝ} (scale : N*ε^2≤b) (dp : 0≤d)
    (op : ‖board211 P Q (energyDriftMatrix U)ᵀ‖≤L)
    {x v y : X} (size : layerSize x≤D) (vel : layerSize v≤E) (force : layerSize y≤Real.sqrt n*A)
    (eq : v=N • slots203 x (drift214 U ε P Q)-d • x+y) :
    Real.sqrt n*layerSize (harmonicAction U x)≤
      E+d*D+A+b*(((k+1:ℕ):ℝ)*(L*D)) := by
  let F := board211 P Q (energyDriftMatrix U)ᵀ
  have np : 0<N := by positivity
  have sn : 1≤Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have bp := (mul_nonneg np.le (sq_nonneg ε)).trans scale
  have lp := (norm_nonneg _).trans op
  have xp := (layer_size_nonneg _).trans size
  have vp := (layer_size_nonneg _).trans vel
  have id : N • harmonicAction U x=(v+d • x-y)-(N*ε^2) • slots203 x F := by
    rw [←harmonic_grade219]
    change N • slots203 x (energyDriftMatrix U)ᵀ=_
    rw [eq,drift214,map_add,map_smul,smul_add,←SemigroupAction.mul_smul]
    unfold F
    abel
  have poly : layerSize (slots203 x F)≤((k+1:ℕ):ℝ)*(L*D) :=
    (slots_size219 F x).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul op size (layer_size_nonneg _) lp) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one sn)
  rw [←mul_assoc,Real.mul_self_sqrt np.le,←real_size219 _ np.le,id]
  have h₁ : layerSize (d • x)≤d*D := by
    rw [real_size219 _ dp]
    exact mul_le_mul_of_nonneg_left size dp
  have h₂ : layerSize ((N*ε^2) • slots203 x F)≤b*(((k+1:ℕ):ℝ)*(L*D)) := by
    rw [real_size219 _ (mul_nonneg np.le (sq_nonneg _))]
    exact mul_le_mul scale poly (layer_size_nonneg _) bp
  refine (sub_size194 _ _).trans ((add_le_add
    ((sub_size194 _ _).trans (add_le_add ((add_size202 _ _).trans (add_le_add vel h₁)) force))
    h₂).trans ?_)
  have h := mul_le_mul_of_nonneg_right sn
    (by positivity : 0≤E+d*D+b*(((k+1:ℕ):ℝ)*(L*D)))
  linarith

end
end SlabHeat3D.EulerSum
