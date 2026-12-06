import SlabHeat3D.Four148Middle
import SlabHeat3D.Quartic148Read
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
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε

/-- Signed remainder of the lower corrections after the two-l read. -/
def crossSame148 (V : Root) (ν ε T : ℝ) (A : ℝ → Quad) (η : ℝ) :=
  quarticRead148 1 V ν ε 0 T (η/n) (A η)+quarticRead148 2 V ν ε 0 T (η/n) (A η)+
    sourceRead ν 1 ε T (η/n) (wick152 V (same152 V (gibbs n M ν 1 ε)
      (Matrix.of (A η)) 0 T (η/n)))

theorem splitQuartic148 (hn : 0<n) {T : ℝ} (ht : 0≤T) (A : ℝ → Quad) (η : ℝ) :
    quarticSame148 U ν ε T A η=crossSame148 U ν ε T A η+
      quarticRead148 0 U ν ε 0 T (η/n) (A η) := by
  let R := sourceRead (n:=n) (M:=M) ν 1 ε T (η/n)
  have add (X Y : ComplexSlots J 4) :
      R (energyAppellTensor U G (X+Y))=R (energyAppellTensor U G X)+R (energyAppellTensor U G Y) := by
    have e : energyAppellTensor U G (X+Y)=energyAppellTensor U G X+energyAppellTensor U G Y := by
      funext x
      simp only [energyAppellTensor,Pi.add_apply,mul_add,sum_add_distrib]
    rw [e]
    exact (oscillatory_reads p a hn ht (η/n)).add (wick_tensor_mem _ _ _) (wick_tensor_mem _ _ _)
  unfold R at add
  simp only [quarticSame148,crossSame148,quarticRead148,quartic148_classes,add]
  ring

end
end SlabHeat3D.EulerSum
