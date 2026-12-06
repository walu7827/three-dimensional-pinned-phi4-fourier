import SlabHeat3D.SixthExpansion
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

/-- The signed correction in (154), still including the coincident-site term. -/
def correction148 (V : Root) (ν ε T ξ : ℝ) (K : ComplexSlots J 6) :=
  let μ := gibbs n M ν 1 ε
  let d := inside148 V μ (referenceGibbs V)
  sourceRead ν 1 ε T ξ (energyAppellTensor V μ (collect148 K d 4))+
    sourceRead ν 1 ε T ξ (energyAppellTensor V μ (collect148 K d 2))

theorem source148_change {A : Quad} (h : ReturnInput A) (hn : 0<n)
    {L T : ℝ} (l : 0≤L) (t : 0≤T) (ξ : ℝ) :
    let K := cut148 U A L T ξ
    sourceRead ν 1 ε T ξ (energyAppellTensor U H K)=
      sourceRead ν 1 ε T ξ (energyAppellTensor U G K)+correction148 U ν ε T ξ K := by
  intro K
  let d := inside148 U G H
  have m₆ := wick_tensor_mem U G K
  have m₄ := phase_polys_mono (show 4≤6 by decide) (wick_tensor_mem U G (collect148 K d 4))
  have m₂ := phase_polys_mono (show 2≤6 by decide) (wick_tensor_mem U G (collect148 K d 2))
  have r := oscillatory_reads (M:=M) p a hn t ξ (k:=6)
  have e := r17_148 p a s h l T ξ
  change energyAppellTensor U H K=energyAppellTensor U G K+
    energyAppellTensor U G (collect148 K d 4)+energyAppellTensor U G (collect148 K d 2) at e
  rw [e,r.add (Submodule.add_mem _ m₆ m₄) m₂,r.add m₆ m₄,add_assoc]
  rfl

/-- At zero lower cut the leading term has precisely the two rises
and unit time weight in (181). All frequency weights are inside A. -/
theorem source148_density (A : ℝ → Quad) (h : ∀ η,ReturnInput (A η)) (hn : 0<n)
    {T : ℝ} (t : 0≤T) (η : ℝ) :
    sixthRead U ν ε T (η/n) (A η)=
      densityFrequency p zero_le_one a s T (fun _ => 1) (fun _ => 1)
        (fun r => halfSlots (A r)) η+
      correction148 U ν ε T (η/n) (returnSixSlots U (A η) T (η/n)) := by
  have hw : MemLp (portPhase (η/n)) 2 (volume.restrict (Icc 0 T)) := by
    simpa only [one_mul] using weighted_cont_mem (R:=T) (memLp_const (1:ℂ)) (phase_cont (η/n))
  have e := source148_change p a s (h η) hn (le_refl 0) t (η/n)
  dsimp only at e
  rw [sixthRead,densityFrequency]
  simp only [one_mul,←(integrated_labelled_sixth U hw (h η).1).2]
  exact e

end
end SlabHeat3D.EulerSum
