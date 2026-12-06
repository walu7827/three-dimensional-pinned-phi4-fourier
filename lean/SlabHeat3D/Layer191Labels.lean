import SlabHeat3D.Tail200Limit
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
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
open Matrix

variable {k : ℕ}
local notation "Root" => Matrix S S ℝ

/-- One choice of differentiated leg at each raise. The labels are
independent of the board size. The newest three legs occupy slots 0,1,2. -/
def Path191 : ℕ → Type
  | 0 => Unit
  | j+1 => Path191 j × Fin (layerPred j+1)

instance path191Fintype : (j : ℕ) → Fintype (Path191 j)
  | 0 => inferInstanceAs (Fintype Unit)
  | j+1 =>
    letI := path191Fintype j
    inferInstanceAs (Fintype (Path191 j × Fin (layerPred j+1)))

/-- Keep the sign of the raise. Moving d to the front fixes the order
of all surviving old legs, including any older siblings. -/
def rise191 (V : Root) (x : ComplexSlots J (k+1)) (d : Fin (k+1)) :=
  -rawRise V⁻¹ (x ∘ slotPerm (Equiv.swap 0 d))

theorem rise191_sum (V : Root) (x : ComplexSlots J (k+1)) :
    complexRaise V⁻¹ x=symSlots (∑ d,rise191 V x d) := by
  rw [raise_labelled,sum_comm]
  change -symSlots (∑ d,rawRise V⁻¹ (x ∘ slotPerm (Equiv.swap 0 d)))=_
  simp only [rise191,sum_neg_distrib]
  exact (show ∀ y : ComplexSlots J (k+3),-symSlots y=symSlots (-y) from fun y => by
    simpa using (sym_slots_smul (-1) y).symm) _

local notation "z" => ((Real.sqrt n : ℂ)⁻¹)

/-- One unsymmetrized V_j of (191). Each time integration contributes
exactly one inverse square root. The seed at j=0 is the input matrix. -/
def v191 (V : Root) (B ξ : ℝ) (x : ComplexSlots J 2) :
    (j : ℕ) → Path191 j → ComplexSlots J (layerPred j+1) :=
  Nat.rec (motive:=fun j => Path191 j → ComplexSlots J (layerPred j+1))
    (fun _ => x) (fun j prev t =>
      let u : Path191 j × Fin (layerPred j+1) := t
      let r := growingWindows B n
      z • layerIntegral V (r j) (paperWeights r (fun _ => 1) ξ j)
        (rise191 V (prev u.1) u.2))

/-- The corresponding incoming U_{j+1}, before propagation. -/
def u191 (V : Root) (B ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) (t : Path191 (j+1)) : ComplexSlots J (layerPred j+3) :=
  let u : Path191 j × Fin (layerPred j+1) := t
  rise191 V (v191 V B ξ x j u.1) u.2

theorem u191_sum (V : Root) (B ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) :
    symSlots (∑ t : Path191 (j+1),u191 V B ξ x j t)=complexRaise V⁻¹ (∑ t : Path191 j,v191 V B ξ x j t) := by
  change symSlots (∑ t : Path191 j × Fin (layerPred j+1),
    rise191 V (v191 V B ξ x j t.1) t.2)=_
  rw [Fintype.sum_prod_type,sym_slots_sum]
  simp_rw [←rise191_sum]
  exact (map_sum (complexRaiseMap V⁻¹) _ _).symm

end
end SlabHeat3D.EulerSum
