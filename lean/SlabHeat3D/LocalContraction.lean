import SlabHeat3D.FrozenBlocks
import SlabHeat3D.FourRowsLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "N" => Fin (n+1)
local notation "V" => slabVolume n M

local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

/-- The right record is reversed in momentum and evaluated at minus
the wave vector under ordinary transpose, without complex conjugation. -/
def localBracket (C F : Sym) (s t : Bool) (x : PacketPoint) :=
  ((if s then F x else 1)*C x*
    (if t then turnSymbol (F (reverseWave x)) else 1)ᵀ) s t

def localContraction (C F : Sym) (X : ℝ) :=
  let R := localBracket C F
  let Q := R false false
  6*localFour Q Q Q (R true true) X+18*localFour Q Q (R false true) (R true false) X

variable {A B : ∀ n,Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ} {C F : Sym}

theorem bracket_rows (a : HasBlocks A C) (b : HasBlocks B F) (s t : Bool) :
    HasRows (m:=m) (fun n x y => recordBracket (A n) (B n) s t (x,y))
      (localBracket C F s t) :=
  blocks_mul (blocks_mul (blocks_choice b s) a)
    (blocks_transpose (blocks_choice (blocks_reverse b) t)) s t

theorem frozen_contraction_limit (hm : Tendsto m atTop atTop)
    (a : HasBlocks A C) (b : HasBlocks B F) :
    Tendsto (fun n => signedContraction (A n) (B n)) atTop
      (𝓝 (∫ X in (0:ℝ)..1,localContraction C F X)) := by
  have h := bracket_rows a b
  have q := h false false
  obtain ⟨c,t⟩ := four_rows_limit hm q q q (h true true)
  obtain ⟨d,s⟩ := four_rows_limit hm q q (h false true) (h true false)
  unfold localContraction
  dsimp only
  rw [intervalIntegral.integral_add
    ((c.const_mul _).intervalIntegrable _ _) ((d.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact (t.const_mul 6).add (s.const_mul 18)

end
end SlabHeat3D
