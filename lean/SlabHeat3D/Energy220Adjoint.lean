import SlabHeat3D.Energy220Pair
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
open PacketTopology Fin.CommRing
open scoped ComplexConjugate Interval
local notation "G" => Matrix J J ℝ
local notation "X" => ComplexSlots J (k+1)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "C" => (energyDriftMatrix W)ᵀ
local notation "L" => ((k+1:ℕ):ℝ)
local notation "F" => (Nat.factorial (k+1):ℝ)

/-- Both faces occur in the symmetric part of the actual drift. -/
theorem adjoint_small220 (hn : 0<n) (x : X) {t : ℝ}
    (h : layerSize (harmonicAction W x)≤t)
    (j : ∀ i,layerSize (leg194 (band204 0) i x)≤t) :
    layerSize (slots203 x Cᵀ)≤(2*L+1)*t := by
  let A : G := mom204 (mask204 0)
  have b : A*band204 0=A := by
    simp [A,mom204,band204,fromBlocks_multiply,mask_mul204 le_rfl]
  have g : layerSize (slots203 x A)≤L*t := by
    apply legs_bound220
    intro i
    rw [←b,compose203]
    exact (leg_size202 ..).trans ((mul_le_of_le_one_left (layer_size_nonneg _)
      ((mom_norm204 _).trans (mask_norm204 0))).trans (j i))
  have e : Cᵀ= -((2:ℝ) • A)-C := by
    have q := sym204 (M:=M) p a s hn
    rw [neg_smul] at q
    change C+Cᵀ= -((2:ℝ) • A) at q
    rw [←q]; abel
  have d : slots203 x C=harmonicAction W x := harmonic_grade219 W x
  rw [e,map_sub,map_neg,map_smul,d,←pack_norm204,map_sub,map_neg,map_smul]
  refine (norm_sub_le ..).trans ?_
  rw [norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2),pack_norm204,pack_norm204]
  linarith

theorem exchange_energy220 (A : G) (x : X) {b g t : ℝ}
    (bp : 0≤b) (gp : 0≤g) (size : layerSize x≤b) (op : ‖A‖≤g)
    (h : layerSize (harmonicAction W x)≤t)
    (adj : layerSize (slots203 x Cᵀ)≤(2*L+1)*t) :
    |energy220 x (slots203 x (comm207 C A))|≤
      (F*(L*(g*b))*(2*L+1)+F*b*(L*g))*t := by
  have e : slots203 x (comm207 C A)=
      slots203 (slots203 x A) C-slots203 (harmonicAction W x) A := by
    change (∑ i,leg194 (comm207 C A) i x)=_
    simp_rw [harmonic_comm207,←harmonic_grade219]
    rw [sum_sub_distrib,←map_sum]
    rfl
  have q (y : X) {v : ℝ} (z : layerSize y≤v) : layerSize (slots203 y A)≤L*(g*v) :=
    (slots_size219 ..).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul op z (layer_size_nonneg _) gp) (by positivity))
  rw [e,map_sub,energy_adj220]
  refine (abs_sub _ _).trans ((add_le_add (energy_bound220 ..) (energy_bound220 ..)).trans ?_)
  calc
    _ ≤ F*(L*(g*b))*((2*L+1)*t)+F*b*(L*(g*t)) := by
      have z := q x size
      have v := q _ h
      have nn := layer_size_nonneg (slots203 x Cᵀ)
      have nn' := layer_size_nonneg (slots203 (harmonicAction W x) A)
      gcongr
    _ = _ := by ring

end
end SlabHeat3D.EulerSum
