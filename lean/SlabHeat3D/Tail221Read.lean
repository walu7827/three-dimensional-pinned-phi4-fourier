import SlabHeat3D.Energy220Physical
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
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "O" => complexObservable p zero_le_one a W
variable {B : ℝ}
local notation "F" => slabRead (n:=n) (M:=M) ν 1 ε B
local notation "X" => ComplexSlots J (k+1)

/-- Apply (212) to the actual raised grade in (221). The size estimate
is (215) on both the state and its velocity, before symmetrization. -/
theorem raised_read221 (hn : 0<n) (hb : 0≤B)
    (small : ε*Real.exp (fullGradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)≤1/10)
    {x v : ℝ → X} (cv : Continuous v) (dx : ∀ r,HasDerivAt x (v r) r)
    {D : ℝ} (dp : 0≤D)
    (q : ∀ r ∈ Icc (0:ℝ) B,layerSize (x r)≤D ∧ layerSize (v r)≤D) :
    ‖F (fun r => O (complexRaise W⁻¹ (x r)))‖≤
      readCost218 B k*(((k:ℝ)+1)*Real.sqrt ((1/ν^2)^3)*D) := by
  let A := ((complexRaiseMap (k:=k) W⁻¹).restrictScalars ℝ).toContinuousLinearMap
  have b (y : X) (u : layerSize y≤D) :
      layerSize (A y)≤((k:ℝ)+1)*Real.sqrt ((1/ν^2)^3)*D :=
    (direct_raise_size p zero_le_one a s y).trans
      (mul_le_mul_of_nonneg_left u (by positivity))
  have e := read_bound218 p a s hn hb small
    (show 0≤((k:ℝ)+1)*Real.sqrt ((1/ν^2)^3)*D by positivity)
    (A.continuous.comp cv) (x:=A ∘ x)
    (fun r => A.hasFDerivAt.comp_hasDerivAt r (dx r))
    (fun r hr => ⟨b _ (q r hr).1,b _ (q r hr).2⟩)
  have eq : read218 p a s B (A ∘ x)=F (fun r => O (complexRaise W⁻¹ (x r))) := by
    unfold read218
    congr 1
    funext r
    exact grade_eq213 p a s (A (x r))
  rwa [eq] at e

end
end SlabHeat3D.EulerSum
