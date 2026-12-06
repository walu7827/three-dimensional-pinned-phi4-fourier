import SlabHeat3D.Limit222Pair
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

variable {α ℓ : ℝ}
local notation "j" => ((k+1:ℕ):ℝ)

variable (P Q : RealPoly211) (K : ℕ) (H : SlotLevel n M l 0)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
local notation "z" => wave220 p a s B P Q K H w cw.continuous
local notation "u" => state214 W ε P Q K H w
local notation "b" => fun i => same221 p a s B P Q K H w cw.continuous i-
  down221 p a s B P Q K H w cw.continuous (i+1)

include sw in
/-- Restore the damping in a retained summand after (220), line two. -/
theorem row222 (i : ℕ) (hn : 0<n) (hb : 0≤B) (ap : 0≤α) (lp : 0≤ℓ)
    {δ t : ℝ} (dp : 0≤δ)
    (op : ‖D206 ν-board211 P Q ((bareSpin ν : Matrix J J ℝ)ᵀ)‖≤δ)
    (sm : ε*Real.exp (fullGradeExponent ν 1*(((2*(l+i)+4:ℕ):ℝ)+1)^4)≤1/10)
    (h : let e := fun r => (n:ℝ) • (O (slots203 (u i r) (drift214 W ε P Q))-
          layerSame p zero_le_one a (z i) r)-
          (n:ℝ) • layerDown p zero_le_one a (z (i+1)) r
      ‖F e-ℓ • F (fun r => O (slots203 (u i r)
        (board211 P Q (bareSpin ν)ᵀ-D206 ν)))‖≤t) :
    ‖F (b i)‖≤t+gradeCost220 B*Real.exp (α*B)*
      (weight222 l K ℓ δ i*norm222 B α (u i)) := by
  have c (j' : ℕ) := state_cont214 W ε P Q K H cw.continuous j'
  have cb : Continuous (b i) := by
    dsimp only
    rw [same_eq221,down_eq221]
    exact (Continuous.comp (ContinuousLinearMap.continuous _) (c i)).sub
      (Continuous.comp (ContinuousLinearMap.continuous _) (c (i+1)))
  have cv := state_cont214 W ε P Q K H (cw.continuous_deriv (by simp)) i
  have dx := state_deriv218 W ε P Q K H cw sw i
  refine pair222 p a s hn hb ap lp sm cv dx (damping_pos215 l K i) dp
    ((norm_sub_rev ..).le.trans op) cb ?_
  dsimp only at h
  have eq : b i+(fun r => O (damping214 l K i • u i r))=
      fun r => (n:ℝ) • (O (slots203 (u i r) (drift214 W ε P Q))-
        layerSame p zero_le_one a (z i) r)-
        (n:ℝ) • layerDown p zero_le_one a (z (i+1)) r := by
    funext r
    simp only [same221,down221,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,←grade_eq213,
      map_sub,map_smul,smul_sub]
    abel
  rwa [eq]

end
end SlabHeat3D.EulerSum
