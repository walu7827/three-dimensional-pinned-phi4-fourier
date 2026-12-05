import SlabHeat3D.BareWaveTest
import SlabHeat3D.BareIntegralLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix

local notation "Entries" => Bool → Bool → PacketPoint → ℂ

/-- R9 (77) in its size-first meaning. For each scalar polynomial input
the inner limit is on the original bare periodic Gaussian space. Then
the projected Fejér order tends to infinity. Both limits are identified. -/
def BareRayRead (m : ℕ → ℕ) [∀ n,NeZero (m n)] (ν L : ℝ)
    (F : Entries) (f : PacketPoint → ℂ) : Prop :=
  let p := fun j => scalarPolynomial (bareRayModes F j)
  let a := fun j => bareDiagonal ν (branchMatrix (p j))
  let d := bareDiagonal ν (branchMatrix f)
  ∀ᵐ X ∂cellLaw,
    BareWaveLimit X p f ∧
    (∀ t ∈ Icc (0:ℝ) L,BareWaveLimit X (fun j => a j t) (d t)) ∧
    BareWaveLimit X (fun j x => ∫ t in Ioc 0 L,a j t x) (fun x => ∫ t in Ioc 0 L,d t x) ∧
    ∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
      let h := scalarPolynomial T
      let pair := fun j n t => (∫ z,bareForceIntegrand ν h (p j) X t z
        ∂energyNormal (SlabCoord (Site n (m n))))/(slabVolume n (m n):ℂ)
      ∀ j,(∀ t ∈ Icc (0:ℝ) L,Tendsto (fun n => pair j n t) atTop
          (𝓝 (∫ k : SlabWave,h (X,k)*a j t (X,k) ∂waveLaw))) ∧
        Tendsto (fun n => ∫ t in Ioc 0 L,pair j n t) atTop
          (𝓝 (∫ k : SlabWave,h (X,k)*(∫ t in Ioc 0 L,a j t (X,k)) ∂waveLaw))

end
end SlabHeat3D
