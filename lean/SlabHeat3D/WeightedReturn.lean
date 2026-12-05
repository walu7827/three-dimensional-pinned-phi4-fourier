import SlabHeat3D.ReturnSplit
import SlabHeat3D.ReturnIntegralError
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix (Site n M) (Site n M) ℝ
local notation "Quad" => J → J → ℂ
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "C₀" => hartreeProfile n M p zero_le_one he s
open Matrix

open scoped ComplexConjugate

local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

def WeightedReturn (U : Root) (c : Field n M) (ν e B : ℝ) (A : ℝ → Quad)
    (b : ℝ → ℂ) (u : Fin (n+1) → ℂ) (z : ℝ → H) (a y : ℂ) (r : ℝ) : Prop :=
  let h := fun η => b η*sourceRead ν 1 e (B*n) (η/n) (highReturn U c (A η) (B*n) (η/n))
  let v := fun η => b η*frequencyPacketRead U ν e B u z η
  (∀ η,ReturnProjection U c (A η) (B*n) (η/n)) ∧ Integrable h ∧ Integrable v ∧
    dist y (a*((∫ η,h η)-(∫ η,v η)))<r

theorem weighted_return (hn : 0<n) (hb : 0≤B) {A : ℝ → Quad}
    (sym : ∀ η i j,A η i j=A η j i)
    (odd : ∀ η i j,A η (packetMirror i) (packetMirror j)= -A η i j)
    {b : ℝ → ℂ} {u : Fin (n+1) → ℂ} {z : ℝ → H} {a y : ℂ} {r K : ℝ}
    (kp : 0<K) (bound : ‖a‖≤K)
    (q : FrequencyProjection W C₀ ν e B A b u z (r/2/K))
    (d : let f := fun η => b η*sourceRead ν 1 e (B*n) (η/n)
            (duhamelForce W C₀ (B*n) (η/n) (fourthWick W (A η)))
         Integrable f ∧ dist y (a*(∫ η,f η))<r/2) :
    WeightedReturn W C₀ ν e B A b u z a y r := by
  obtain ⟨_,i,j,_,h⟩ := q
  have t := return_integral_error kp bound d.1 i
    (h:=fun η => b η*sourceRead ν 1 e (B*n) (η/n) (highReturn W C₀ (A η) (B*n) (η/n)))
    (fun η => by
      simp only [frequencyFullRead,high_return_read p he s hn (mul_nonneg hb (Nat.cast_nonneg n)),mul_sub]) d.2 h
  exact ⟨fun η => return_split p he s (sym η) (odd η) _ _,t.1,j,t.2⟩

theorem return_prefactors {ε : ℕ → ℝ}
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∀ᶠ n : ℕ in atTop,‖(ε n:ℂ)^2*((n:ℂ)+1)‖≤2*(ℓ+1) ∧
      ‖(ε n:ℂ)^2*n‖≤2*(ℓ+1) := by
  filter_upwards [eventually_ge_atTop 1,scale.eventually_lt_const (by linarith : ℓ<ℓ+1)]
    with n hn h
  have b : (1:ℝ)≤n := by exact_mod_cast hn
  have c : ‖(n:ℂ)+1‖=(n:ℝ)+1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [norm_mul,norm_mul,c,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_natCast]
  constructor <;> nlinarith [mul_nonneg (sq_nonneg (ε n)) (sub_nonneg.mpr b),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (ε n))]

end
end SlabHeat3D
