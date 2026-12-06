import SlabHeat3D.Tail221Point
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

variable {n M k l : ℕ} [NeZero M]
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "O" => complexObservable p zero_le_one a W
variable (B : ℝ)
local notation "F" => slabRead (n:=n) (M:=M) ν 1 ε B

local notation "G" => gibbs n M ν 1 ε
local notation "Y" => Lp ℂ 2 G

variable (P Q : RealPoly211) (K : ℕ) (y : SlotLevel n M l 0)
    (w : ℝ → ℂ) (cw : Continuous w)
local notation "z" => wave220 p a s B P Q K y w cw
local notation "u" => state214 W ε P Q K y w

/-- The same-degree difference in (221), including the damping. -/
def same221 (i : ℕ) : ℝ → Y :=
  (fun r => O ((n:ℝ) • slots203 (u i r) (drift214 W ε P Q)-
    damping214 l K i • u i r))-(n:ℝ) • layerSame p zero_le_one a (z i)

/-- Index by the input, as in the summability argument after (221). -/
def down221 (i : ℕ) : ℝ → Y := (n:ℝ) • layerDown p zero_le_one a (z i)

theorem same_eq221 (i : ℕ) :
    same221 p a s B P Q K y w cw i=
      sameMap221 p a s P Q (damping214 l K i) ∘ u i := by
  funext r
  simp only [same221,Pi.sub_apply,Pi.smul_apply,layerSame,block_state220,Function.comp_apply,
    sameMap221,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,grade_eq213]
  rfl

theorem down_eq221 (i : ℕ) :
    down221 p a s B P Q K y w cw i=lowerMap221 p a s ∘ u i := by
  funext r
  simp only [down221,Pi.smul_apply,layerDown,block_state220]
  rfl

theorem split_read221 (hn : 0<n) (hb : 0≤B) (i : ℕ) :
    F (same221 p a s B P Q K y w cw i-down221 p a s B P Q K y w cw (i+1))=
      F (same221 p a s B P Q K y w cw i)-F (down221 p a s B P Q K y w cw (i+1)) := by
  rw [same_eq221,down_eq221]
  exact slab_read_sub p zero_le_one a hn hb
    (((sameMap221 p a s P Q (damping214 l K i) (k:=2*(l+i))).continuous.comp (state_cont214 W ε P Q K y cw i)).continuousOn)
    (((lowerMap221 p a s (k:=2*(l+(i+1)))).continuous.comp (state_cont214 W ε P Q K y cw (i+1))).continuousOn)

end
end SlabHeat3D.EulerSum
