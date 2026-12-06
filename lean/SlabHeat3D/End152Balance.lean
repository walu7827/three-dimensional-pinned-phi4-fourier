import SlabHeat3D.End152Linear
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

def testE152 (A : Mat) (T ξ : ℝ) :=
  wick152 U (odd152 (collect152 fun v w y z => error152 U K Δ ε A v w y z 0 T ξ))

/-- The two signed source reads that remain after treating both endpoints. -/
def interior152 (T : ℝ) (A : ℝ → J → J → ℂ) (η : ℝ) :=
  let R := sourceRead (n:=n) (M:=M) ν 1 ε T (η/n)
  let H := hartreePerturbation (hartreeProfile n M p zero_le_one a s)
  R (testE152 p a s (Matrix.of (A η)) T (η/n))-
    (ε:ℂ)*R (H (testQ152 p a s (Matrix.of (A η)) T (η/n)))

theorem endpoint152_balance (hp : 0<ε) (hn : 0<n) {T : ℝ} (ht : 0≤T)
    (A : ℝ → J → J → ℂ) (η : ℝ) :
    sameOnly148 U ν ε T A η=
      end152 p a s (fun x => Matrix.of (A x)) T η-initial152 p a s T (η/n) (A η)+
        interior152 p a s T A η := by
  unfold sameOnly148
  rw [r17_152_source p a s hp hn _ le_rfl ht]
  dsimp only [end152,initial152,interior152,testE152,testQ152,rawQ152]
  ring

end
end SlabHeat3D.EulerSum
