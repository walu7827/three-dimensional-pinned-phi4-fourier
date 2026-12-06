import SlabHeat3D.Transfer44Diagonal
import SlabHeat3D.Transfer44Inputs
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

/-- The same open propagator is used on both sides, at the actual time. -/
def pairBoard44 (D : Root) (t : ℝ) (L R F : Mat) : Mat :=
  L*evolutionMatrix D t*F*(R*evolutionMatrix D t)ᵀ

theorem transfer44_flow {t : ℝ} (ht : 0≤t) :
    RowHSApprox Vol (evolutionMatrix U t) (evolutionMatrix U t) 1 0 := by
  apply row_approx_same _ zero_le_one
  intro z
  rw [one_mul]
  have h := slab_evolution_contract p a s ht z
  exact h

/-- Propagate the three normalized HS errors in (96) before taking the
diagonal. The coefficient is independent of time and of the tolerance. -/
theorem transfer44_product {L R F X Y Z : Mat} {l r b d t : ℝ}
    (x : RowHSApprox Vol L X l d) (y : RowHSApprox Vol R Y r d)
    (z : RowHSApprox Vol F Z b d) (ht : 0≤t) :
    RowHSApprox Vol (pairBoard44 U t L R F) (pairBoard44 U t X Y Z)
      (l*b*r) ((r*(b+l)+l*b)*d) := by
  have w := transfer44_flow (n:=n) (M:=M) p a s ht
  have h := short_row_mul (short_row_mul (short_row_mul x w) z)
    (C:=(R*evolutionMatrix U t)ᵀ) (D:=(Y*evolutionMatrix U t)ᵀ) (row_approx_flip (short_row_mul y w))
  simp only [mul_one,one_mul,mul_zero,add_zero] at h
  rw [show (r*(b+l)+l*b)*d=r*(b*d+l*d)+l*b*d by ring]
  exact h

end
end SlabHeat3D.EulerSum
