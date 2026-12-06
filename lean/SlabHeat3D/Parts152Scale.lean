import SlabHeat3D.Parts152Estimate
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
open Matrix

theorem generator152_scale (hp : 0<ε) (hn : 0<n) {A : Mat} {d L B : ℝ}
    (k : 0≤d) (h : PairBound A d) (l : 0≤L) (u : L≤B*n) (v w y z : Fin 4) (η : ℝ) :
    size44 (generator152 U (q152 U K Δ ε A v w y z L (B*n) (η/n)))/(ε*n)≤
      size44 (main151 U K Δ ε A v w y z L (B*n) (η/n))/(ε*n)+
        (Real.sqrt 2*((|η| *B+2)*cost152 ν d))*(1/(n:ℝ)) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have b : |η/(n:ℝ)| *(B*n-L)≤|η| *B := by
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ l) (abs_nonneg _)).trans_eq ?_
    rw [abs_div,abs_of_pos hn']
    field_simp
  have c := cost152_nonneg ν d
  refine (div_le_div_of_nonneg_right
    (generator152_bound p a s hp k h l u v w y z (η/n)) (by positivity)).trans ?_
  rw [add_div]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add b (le_refl 2)) (mul_nonneg c a))
    (Real.sqrt_nonneg 2)) (mul_nonneg a hn'.le)).trans_eq ?_)
  field_simp

end
end SlabHeat3D.EulerSum
