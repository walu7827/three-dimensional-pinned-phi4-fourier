import SlabHeat3D.Double148Read
import SlabHeat3D.MiddleExpansion
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

local notation "Quad" => J → J → ℂ

/-- Terms still needed in (154) after the double covariance difference.
The fourth degree and the two mixed fourth cumulants remain signed. -/
def remaining148 (V : Root) (ν ε T : ℝ) (A : ℝ → Quad) (η : ℝ) :=
  let μ := gibbs n M ν 1 ε
  let X := raw148 V (Matrix.of (A η)) 0 T (η/n)
  let B := sourceRead (n:=n) (M:=M) ν 1 ε T (η/n)
  B (energyAppellTensor V μ (collect148 X (inside148 V μ (referenceGibbs V)) 4))+
    (B (wick152 V (same152 V μ (Matrix.of (A η)) 0 T (η/n)))+
    B (piece148 V μ X (connected148 V μ 2))+B (piece148 V μ X (connected148 V μ 3)))

theorem lowerDouble148 (hn : 0<n) {T : ℝ} (ht : 0≤T)
    (A : ℝ → Quad) (η : ℝ) (h : ReturnInput (A η)) :
    lower148 U ν ε T A η=remaining148 U ν ε T A η+
      doubleRead148 U ν ε 0 T (η/n) (A η) := by
  have e : returnSixSlots U (A η) T (η/n)=cut148 U (Matrix.of (A η)) 0 T (η/n) := rfl
  let X := raw148 U (Matrix.of (A η)) 0 T (η/n)
  have m (d) : piece148 U G X d ∈ phasePolys n M 2 :=
    wick_tensor_mem U G (collect148 X d 2)
  have w := wick152_poly p a s (same152 U G (Matrix.of (A η)) 0 T (η/n))
  have r := oscillatory_reads (M:=M) p a hn ht (η/n) (k:=2)
  rw [lower148,e]
  dsimp only [correction148]
  rw [unaverage148 p a s _ _ _ _ (k:=4) (.inr rfl)]
  have q := quadratic148_exact p a s (A:=Matrix.of (A η)) h 0 T (η/n)
  change sourceRead ν 1 ε T (η/n) (energyAppellTensor U G (collect148 X (inside148 U G H) 4))+
    sourceRead ν 1 ε T (η/n) (piece148 U G (cut148 U (Matrix.of (A η)) 0 T (η/n)) (inside148 U G H))=_
  rw [q]
  have g := Submodule.add_mem _ w (m (connected148 U G 2))
  have j := Submodule.add_mem _ g (m (connected148 U G 3))
  rw [r.add j (m (paired148 U G H)),r.add g (m _),r.add w (m _),←add_assoc]
  rfl

end
end SlabHeat3D.EulerSum
