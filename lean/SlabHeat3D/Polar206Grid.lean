import SlabHeat3D.Polar206Exchange
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Sym" => SlabWave → Matrix Bool Bool ℂ
local notation "Mat" => Matrix Bool Bool ℂ
local notation "B∞" => infiniteSymbol205 ν

def D206 (ν : ℝ) : G := sampled205 (diagonal206 ν)
def Z206 (ν : ℝ) : G := sampled205 (exchange206 ν)

theorem spin_action206 (p : 0<ν) :
    BareGridAction 0 (complexStiffness ((bareSpin ν : G)ᵀ)) (fun z => spin206 ν z.2) := by
  intro v k i
  rw [bare_spin_skew p]
  have a := bare_root_fourier p (fun x => v (.inl x)) k
  have b := congrArg Neg.neg (bare_root_fourier p (fun x => v (.inr x)) k)
  cases i
  · simpa [gridPair,gridTransform,spin206,energyIndex,bareSpin,complexStiffness,
      mulVec,dotProduct,Fintype.sum_sum_type,mul_neg,neg_mul] using b
  · simpa [gridPair,gridTransform,spin206,energyIndex,bareSpin,complexStiffness,
      mulVec,dotProduct,Fintype.sum_sum_type] using a

private theorem action_sub206 {A C : G} {F H : PacketPoint → Mat}
    (a : BareGridAction 0 (complexStiffness A) F) (b : BareGridAction 0 (complexStiffness C) H) :
    BareGridAction 0 (complexStiffness (A-C)) (fun z => F z-H z) := by
  have e : complexStiffness (A-C)=complexStiffness A-complexStiffness C := by
    ext; simp [complexStiffness]
  intro v k i
  rw [e,sub_mulVec]
  simp only [Matrix.sub_apply,sub_mul,sum_sub_distrib,←a v k i,←b v k i]
  simp only [gridPair,gridTransform,Pi.sub_apply,mul_sub,sum_sub_distrib]

private theorem action_mul206 {A C : G} {F H : PacketPoint → Mat}
    (a : BareGridAction 0 (complexStiffness A) F) (b : BareGridAction 0 (complexStiffness C) H) :
    BareGridAction 0 (complexStiffness (A*C)) (fun z => F z*H z) := by
  rw [complexStiffness,Matrix.map_mul]
  exact bare_action_mul a b

/-- Exact equality on the sampled board, with the transpose dictated by
the action on a tensor leg. -/
theorem board_exchange206 (p : 0<ν) :
    (infiniteBoard205 ν : G)-D206 ν=(bareSpin ν)ᵀ*Z206 ν-Z206 ν*(bareSpin ν)ᵀ := by
  have a : BareGridAction 0 (complexStiffness (infiniteBoard205 ν : G)) (fun z => B∞ z.2) :=
    infinite_action205 p
  have b : BareGridAction 0 (complexStiffness (D206 ν : G)) (fun z => diagonal206 ν z.2) :=
    sampled_action205 _ (diagonal_real206 p)
  have c : BareGridAction 0 (complexStiffness (Z206 ν : G)) (fun z => exchange206 ν z.2) :=
    sampled_action205 _ (exchange_real206 p)
  have q := action_sub206 (action_mul206 (spin_action206 p) c) (action_mul206 c (spin_action206 p))
  have e (i j : Bool) (x y : I) :=
    (bare_action_entry (action_sub206 a b) i j x y).trans
      ((show bareGridLine 0 (fun z => (B∞ z.2-diagonal206 ν z.2) i j) (-x+y)=_ from
        congrArg (fun F : Sym => bareGridLine 0 (fun z => F z.2 i j) (-x+y))
          (funext (exchange_eq206 p))).trans (bare_action_entry q i j x y).symm)
  ext x y
  apply Complex.ofReal_injective
  have u (z : J) : energyIndex (packetMomentum z) (packetSite z)=z := by cases z <;> rfl
  specialize e (packetMomentum x) (packetMomentum y) (packetSite x) (packetSite y)
  rw [u,u] at e
  exact e

end
end SlabHeat3D.EulerSum
