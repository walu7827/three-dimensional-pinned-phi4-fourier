import SlabHeat3D.WeightedReturn
import SlabHeat3D.ResponseTransform
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "N" => Fin (n+1)
local notation "Quad" => J → J → ℂ
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s

local notation "Root" => Matrix (Site n M) (Site n M) ℝ

/-- Both (116) and (117) use the same response from (106)–(107).
Keep the fourth and sixth returns and both original prefactors. -/
def ResponseReturn (U : Root) (c : Field n M) (ν e ℓ B : ℝ) (A : ℝ → Quad)
    (b : ℝ → ℂ) (u : N → ℂ) (z : ℝ → H) (h v : ℝ → H) (a y : ℂ) (r : ℝ) : Prop :=
  let high := fun η => b η*sourceRead ν 1 e (B*n) (η/n) (highReturn U c (A η) (B*n) (η/n))
  let collision := fun η => b η*responseTransform ℓ B η v (z η)
  IsSlabResponse U ν e ℓ u h v ∧ (∀ η,ReturnProjection U c (A η) (B*n) (η/n)) ∧
    Integrable high ∧ Integrable collision ∧ dist y (a*((∫ η,high η)-(∫ η,collision η)))<r

theorem response_return (hl : 0<ℓ) (hb : 0≤B)
    {A : ℝ → Quad} {b : ℝ → ℂ} {u : N → ℂ} (hu : cMass u=1)
    {z : ℝ → H} {a y : ℂ} {r : ℝ}
    (q : WeightedReturn W (hartreeProfile n M p zero_le_one he s) ν e B A b u z a y r) :
    ResponseReturn W (hartreeProfile n M p zero_le_one he s) ν e ℓ B A b u z
      (responseVector (M:=M) p he s hn hl hu)
      (responseVelocity (M:=M) (ℓ:=ℓ) p he s u) a y r := by
  have eq : frequencyPacketRead W ν e B u z=
      fun η => responseTransform ℓ B η (responseVelocity (M:=M) (ℓ:=ℓ) p he s u) (z η) :=
    funext fun η => response_transform_eq p he s hn hl hb u η (z η)
  unfold WeightedReturn at q
  rw [eq] at q
  exact ⟨slab_response p he s hn hl hu,q⟩

end
end SlabHeat3D
