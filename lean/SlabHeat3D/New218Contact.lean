import SlabHeat3D.New218Tails
import SlabHeat3D.Triple213Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "X" => ComplexSlots J (k+1)
local notation "Pm" => Equiv.Perm (Fin (k+3))
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
open scoped ContDiff Interval

variable {B : ℝ}

/-- R22 (196) inside the R24 clock. The same permutation is removed
by the output symmetrization at each time, before integration. -/
theorem contact_clock218 (hn : 0<n) (hb : 0≤B) (t : ℝ) (σ : Pm)
    (e : LegPair (k+3)) (hit : latest196 σ e) {x : ℝ → X} (cx : Continuous x) :
    let f := fun b c => slabRead ν 1 ε B (fun r => complexObservable p zero_le_one a W
      (symSlots (propagated196 W t (symSlots (x r)) b c)))
    read218 p a s B (leg218 W σ e ∘ born218 W (propMatrix192 W t) k ∘ x)=
      (-1:ℝ) • (f true false+f false true) := by
  let L := fun b c => (contactMap213 W (freshMatrix192 W t b) (freshMatrix192 W t c)
    (Matrix.of (initialReading W t))).comp (tailMap218 W t k)
  have eq (r : ℝ) :
      symSlots (leg218 W σ e (born218 W (propMatrix192 W t) k (x r)))=
        (-1:ℝ) • (L true false (x r)+L false true (x r)) := by
    obtain ⟨τ,h⟩ := marked_pair196 p a s t (symSlots (x r)) σ e hit
    have q := congrArg (fun y => symMap215 y) h
    dsimp only at q
    rw [map_sub,map_neg] at q
    change _= -symSlots (_ ∘ slotPerm τ)-symSlots (_ ∘ slotPerm τ) at q
    rw [sym_slots_permute,sym_slots_permute,sub_eq_add_neg,←neg_add_rev] at q
    rw [neg_one_smul]
    rw [add_comm (L true false (x r))]
    exact q
  dsimp only
  rw [read_eq218]
  simp only [Function.comp_apply,eq,←grade_eq213 p a s]
  change read218 p a s B (fun r => (-1:ℝ) • (L true false (x r)+L false true (x r)))=
    (-1:ℝ) • (read218 p a s B (L true false ∘ x)+read218 p a s B (L false true ∘ x))
  rw [read_smul218 p a s hn]
  exact congrArg (fun z : ℂ => (-1:ℝ) • z) (read_add218 p a s hn hb
    ((L true false).continuous.comp cx) ((L false true).continuous.comp cx))

end
end SlabHeat3D.EulerSum
