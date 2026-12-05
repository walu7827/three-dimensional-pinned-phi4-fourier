import SlabHeat3D.BranchPolynomial
import SlabHeat3D.PacketMirrorTest
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

def reverseWave (x : PacketPoint) : PacketPoint := (x.1,-x.2.1,-x.2.2.1,-x.2.2.2)

def reflectWave (x : PacketPoint) : PacketPoint := (1-x.1,-x.2.1,x.2.2)

/-- Transpose reverses all momentum frequencies and swaps the two indices. -/
def transposeMode (t : SlabMode) : SlabMode where
  output := t.input
  input := t.output
  normal := -t.normal
  first := -t.first
  second := -t.second
  coeff := t.coeff
  continuous := t.continuous

/-- Include the minus sign of the odd projection. Only the normal shift reverses. -/
def oddMirrorMode (t : SlabMode) : SlabMode where
  output := t.output
  input := t.input
  normal := -t.normal
  first := t.first
  second := t.second
  coeff := fun x => -t.coeff (1-x)
  continuous := (t.continuous.comp (continuous_const.sub continuous_id)).neg

theorem transpose_mode_symbol (t : SlabMode) (x : PacketPoint) (i j : Bool) :
    modeSymbol (transposeMode t) x i j=modeSymbol t (reverseWave x) j i := by
  by_cases a : i=t.input <;> by_cases b : j=t.output <;>
    simp [modeSymbol,modeValue,modePhase,transposeMode,reverseWave,a,b]

theorem odd_mirror_mode_symbol (t : SlabMode) (x : PacketPoint) (i j : Bool) :
    modeSymbol (oddMirrorMode t) x i j= -modeSymbol t (reflectWave x) i j := by
  by_cases a : i=t.output <;> by_cases b : j=t.input <;>
    simp [modeSymbol,modeValue,modePhase,oddMirrorMode,reflectWave,a,b]

omit [NeZero M] in
theorem index_eq_iff (a : J) (j : Bool) (b : Site n M) :
    a=energyIndex j b ↔ packetMomentum a=j ∧ packetSite a=b := by
  cases a <;> cases j <;> simp [energyIndex,packetMomentum,packetSite]

theorem transpose_mode_support (t : SlabMode) (a b : J) :
    (packetMomentum b=t.output ∧ a=energyIndex t.input (packetSite b+modeStep t n M)) ↔
    (packetMomentum a=(transposeMode t).output ∧
      b=energyIndex (transposeMode t).input (packetSite a+modeStep (transposeMode t) n M)) := by
  have e : modeStep (transposeMode t) n M= -modeStep t n M := by
    simp [modeStep,transposeMode]
  rw [e,index_eq_iff,index_eq_iff,←sub_eq_add_neg,eq_sub_iff_add_eq]
  change (_ ∧ _ ∧ _) ↔ (packetMomentum a=t.input ∧ packetMomentum b=t.output ∧ _)
  tauto

omit [NeZero M] in
theorem mirror_index_read (a : J) :
    packetMomentum (packetMirror a)=packetMomentum a ∧
    packetSite (packetMirror a)=mirrorSite (packetSite a) := by cases a <;> exact ⟨rfl,rfl⟩

theorem mirror_mode_support (t : SlabMode) (a b : J) :
    (packetMomentum (packetMirror a)=t.output ∧
      packetMirror b=energyIndex t.input (packetSite (packetMirror a)+modeStep t n M)) ↔
    (packetMomentum a=(oddMirrorMode t).output ∧
      b=energyIndex (oddMirrorMode t).input (packetSite a+modeStep (oddMirrorMode t) n M)) := by
  have e (p : Site n M) : mirrorSite (p+modeStep (oddMirrorMode t) n M)=
      mirrorSite p+modeStep t n M := by
    apply Prod.ext
    · change (p.1+((-t.normal:ℤ):N)).rev=p.1.rev+(t.normal:N)
      rw [Fin.rev_add,Int.cast_neg,sub_neg_eq_add]
    · rfl
  rw [index_eq_iff,index_eq_iff,(mirror_index_read a).1,(mirror_index_read a).2,
    (mirror_index_read b).1,(mirror_index_read b).2,←e,mirrorSite.injective.eq_iff]
  rfl

end
end SlabHeat3D
