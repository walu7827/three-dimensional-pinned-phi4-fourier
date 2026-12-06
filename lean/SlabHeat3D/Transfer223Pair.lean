import SlabHeat3D.Transfer223Adjoint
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
local notation "Mat" => Matrix I I ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "Y" => ComplexSlots J (k+3)
local notation "F" => (Nat.factorial (k+1):ℝ)
variable {B ν ε ℓ : ℝ}

/-- Both comparisons in (223) retain b = n ε². The last comparison
passes to ℓ only for the weighted loss used in (224). -/
def agrees223 (b ℓ t drive ret loss : ℝ) : Prop :=
  |drive-b*ret|≤t ∧ |drive-b*loss|≤t ∧ |drive-ℓ*loss|≤t

private theorem combine223 {b t d A R v r h : ℝ} (bp : 0≤b) (dp : 0≤d)
    (rp : 0≤R)
    (u : |v-b*r|≤b*(A*d)) (q : |r-h|≤d) (z : |r|≤R)
    (small : b*(A*d)+b*d+|b-ℓ| * R+|ℓ| * d≤t) :
    agrees223 b ℓ t v r h := by
  have a := abs_sub_le v (b*r) (b*h)
  rw [←mul_sub,abs_mul,abs_of_nonneg bp] at a
  have c := abs_sub_le v (b*r) (ℓ*h)
  have e := abs_sub_le (b*r) (ℓ*r) (ℓ*h)
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul] at e
  have m := mul_le_mul_of_nonneg_left q bp
  have j := mul_le_mul_of_nonneg_left q (abs_nonneg ℓ)
  have f := mul_le_mul_of_nonneg_left z (abs_nonneg (b-ℓ))
  have w := mul_nonneg bp dp
  have g := mul_nonneg (abs_nonneg (b-ℓ)) rp
  have i := mul_nonneg (abs_nonneg ℓ) dp
  exact ⟨by linarith,by linarith,by linarith⟩

theorem pair223 (U : Mat) (a : 0≤ε) {x : X} {y : Y}
    (hx : x ∈ symmetricTensors J (k+1)) (hy : y ∈ symmetricTensors J (k+3))
    {d t c G : ℝ} (dp : 0≤d) (cp : 0≤c) (gp : 0≤G)
    (size : layerSize x≤c) (op : ‖ret218 U B‖≤G)
    (down : layerSize (down218 U k y+ε • slots203 x (ret218 U B))≤ε*d)
    (realPart : |energy220 x (slots203 x (ret218 U B))-
      energy220 x (slots203 x (lossBoard220 ν))|≤d)
    (small : let b := (n:ℝ)*ε^2
             b*(F*c*d)+b*d+|b-ℓ| * (F*c*(((k+1:ℕ):ℝ)*(G*c)))+|ℓ| * d≤t) :
    agrees223 ((n:ℝ)*ε^2) ℓ t ((n:ℝ)*ε*energy220 y (complexRaise U⁻¹ x))
      (energy220 x (slots203 x (ret218 U B))) (energy220 x (slots203 x (lossBoard220 ν))) := by
  refine combine223 (A:=F*c) (by positivity) dp (by positivity) ?_ realPart
    (energy_legs220 _ x size (fun i => (leg_size202 _ i x).trans
      (mul_le_mul op size (layer_size_nonneg _) gp))) small
  rw [adjoint223 U hx hy]
  have h := (energy_bound220 x _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left size (by positivity : 0≤F)) down
      (layer_size_nonneg _) (by positivity))
  rw [map_add,map_smul,smul_eq_mul] at h
  rw [show (n:ℝ)*ε*(-energy220 x (down218 U k y))-
        (n:ℝ)*ε^2*energy220 x (slots203 x (ret218 U B))=
        -((n:ℝ)*ε*(energy220 x (down218 U k y)+ε*energy220 x (slots203 x (ret218 U B)))) by ring,
      abs_neg,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)*ε)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤(n:ℝ)*ε)).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
